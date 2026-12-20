#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

// Inline Pulse text reaches F* as Pulse (#631): a `/\` ending a line, `true`,
// `false`, `bool` and `assert (` are not read as C. Other macros still expand.

// The second `/\` is followed by a space before the line break.
uint32_t conj_line_end(uint32_t x)
  _requires(_inline_pulse(pure (UInt32.v $(x) > 0 /\
                                UInt32.v $(x) < 10 /\ 
                                UInt32.v $(x) <> 5)))
  _ensures(return == x - 1)
{
  return x - 1;
}

#define IN_RANGE(p) _inline_pulse(pure (UInt32.v $(p) > 0 /\
                                        UInt32.v $(p) < 10))
uint32_t conj_in_macro(uint32_t x)
  _requires(IN_RANGE(x))
  _ensures(return == x - 1)
{
  return x - 1;
}

bool true_in_pulse(uint32_t x)
  _requires(x > 0)
  _ensures(_inline_pulse(pure (($(return) <: bool) == true /\ $(return) <> false /\ $(return) == $((_Bool)true))))
{
  return x > 0;
}

void assert_in_pulse(uint32_t x)
  _requires(x < 10)
{
  _ghost_stmt(assert (pure (UInt32.v $(x) < 10)));
}

int32_t limit_in_pulse(int32_t x)
  _requires(_inline_pulse(pure (Int32.v $(x) < INT32_MAX)))
  _ensures(return == x + 1)
{
  return x + 1;
}

// F* reads `f'('a')` as `f'` applied to `'a'`, and `( *)` as `( * )`.
void prime_call(uint32_t x)
  _ensures(_inline_pulse(pure ((fun (f$`: FStar.Char.char -> prop) -> f$`('a') \/ True) (fun _ -> True))))
{
}

void star_section(uint32_t x)
  _ensures(_inline_pulse(pure (( *) 2 3 == 6)))
{
}

// A line splice after any other token is still one.
uint32_t continued(uint32_t x)
  _requires(_inline_pulse(pure (UInt32.v $(x) > 0)\
           ))
  _ensures(return == x - 1)
{
  return x - 1;
}

// An inline Pulse term is parenthesized where it is used (#632), so a
// `forall` does not take in the clauses joined after it.

uint32_t count_up(uint32_t n)
  _requires(n < 100)
  _ensures(return == n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant((_Bool)_inline_pulse(forall (k: nat). k < UInt32.v $(n) ==> k < 100))
    _invariant(i <= n)
  {
    i = i + 1;
  }
  return i;
}

uint32_t count_to_break(uint32_t n)
  _requires(n < 100)
  _ensures(return == n)
{
  uint32_t i = 0;
  while (1)
    _invariant(i <= n)
    _ensures((_Bool)_inline_pulse(forall (k: nat). k < UInt32.v $(i) ==> k < 100))
    _ensures(i == n)
  {
    if (i == n)
      break;
    i = i + 1;
  }
  return i;
}

// Must fail: these verify if an inline Pulse term is not parenthesized, the
// parentheses in comments and literals included.

uint32_t invariant_bad(uint32_t n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant((_Bool)_inline_pulse(forall (k: nat). k < 0 ==> False))
    _invariant(i == 7)
  {
    i = i + 1;
  }
  return i;
}

uint32_t inv_comment_bad(uint32_t n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant((_Bool)_inline_pulse((True (* ( *)) /\ forall (k: nat). k < 0 ==> False (* ) *)))
    _invariant(i == 7)
  {
    i = i + 1;
  }
  return i;
}

uint32_t inv_char_bad(uint32_t n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant((_Bool)_inline_pulse(('(' <> 'a') /\ forall (k: nat). k < 0 ==> (')' <> 'a')))
    _invariant(i == 7)
  {
    i = i + 1;
  }
  return i;
}

uint32_t twice_comment_bad(uint32_t x)
  _requires(x < 10)
  _ensures((_specint)return == (_specint)x * (_specint)_inline_pulse(( (* ( *) 1) + 1 (* ) *)))
{
  return x + 1;
}

// The ownership part of a refinement is parenthesized too.
struct _refine(this.x > 0 &&
               (_slprop)_inline_pulse(if 0 = 0 then emp else emp)) bounded {
  int x;
};

void refine_bad(_out struct bounded *p)
{
  p->x = -5;
}

uint32_t twice_bad(uint32_t x)
  _requires(x < 10)
  _ensures((_specint)return == (_specint)x * (_specint)_inline_pulse(1 + 1))
{
  return x + 1;
}

// A program's own `true` stays its own, even from a file named stdbool.h.
#undef true
#undef false
#include "own/stdbool.h"
int32_t own_true(int32_t x)
  _requires(x > -100 && x < 100)
  _ensures(_inline_pulse(pure (Int32.v $(return) == (if Int32.v $(x) > 0 then true else false))))
{
  return x > 0 ? true : false;
}
