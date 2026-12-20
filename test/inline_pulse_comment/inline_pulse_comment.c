#include "pal.h"
#include <stdint.h>

// An F* comment opened in one inline Pulse clause and closed in a later one
// would erase `i == 7` between them; PAL refuses such a clause.
uint32_t inv_split(uint32_t n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant((_Bool)_inline_pulse(True (* )))
    _invariant(i == 7)
    _invariant((_Bool)_inline_pulse(( *) /\ True))
  {
    i = i + 1;
  }
  return i;
}

// Parentheses that C sees and F* does not, or that F* sees and C does not,
// would let the `forall` take in the next clause: in a comment, a ``name``
// (here one whose lines are joined), a character literal, or what C takes
// for one (`x' ... y'`).
uint32_t inv_paren(void)
  _ensures(return == 7)
{
  uint32_t i = 0;
  while (i < 7)
    _invariant((_Bool)_inline_pulse(True (* ( *) ) /\ forall (k: nat). k < 0 ==> (True (* ) *)))
    _invariant(i <= 7)
  {
    i++;
  }
  return i;
}

uint32_t inv_prime(uint32_t n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant((_Bool)_inline_pulse(let x' = True in True ) /\ forall (k: nat). k < 0 ==> (let y' = True in True))
    _invariant(i == 7)
  {
    i = i + 1;
  }
  return i;
}

uint32_t inv_backtick(uint32_t n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant((_Bool)_inline_pulse(let ``(
`` = True in True ) /\ forall (k: nat). k < 0 ==>
(let ``)
`` = True in True))
    _invariant(i == 7)
  {
    i = i + 1;
  }
  return i;
}

uint32_t inv_chars(uint32_t n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant((_Bool)_inline_pulse((fun (a b: FStar.Char.char) -> True) ' ''(' (* ( *) ) /\ forall (k: nat). k < 0 ==> ((fun (a b: FStar.Char.char) -> True) ' '')' (* ) *)))
    _invariant(i == 7)
  {
    i = i + 1;
  }
  return i;
}

// `$witness` is emitted as nothing, so here it would open an F* comment that
// erases `x = 0`.
uint32_t witness_comment(void)
  _ensures(return == 7)
{
  uint32_t x = 7;
  _ghost_stmt(assert pure True ($witness* ));
  x = 0;
  _ghost_stmt(( *$witness));
  return x;
}

// A fragment that starts with `*` would open a comment with the parenthesis
// put before it.
void slprop_star(void)
  _ensures(_inline_pulse(* ( *) emp))
{
}

// A refused fragment is reported wherever it is: in a returned value's
// refinement, in a `_decreases`, and in `_include_pulse`, `_type` and `_let`.
typedef uint32_t _refine((_Bool)_inline_pulse(let ``a`` = UInt32.v $(this) in ``a`` > 0)) pos3;
pos3 return_refine(void)
{
  return 0;
}

struct _refine((_Bool)_inline_pulse(let ``a`` = Int32.v $(this.x) in ``a`` > 0)) spos {
  int32_t x;
};
struct spos return_struct(void)
{
  struct spos s;
  s.x = -1;
  return s;
}

_rec uint32_t spin(uint32_t n)
  _decreases((_specint)_inline_pulse(let ``a`` = UInt32.v $(n) in ``a``))
  _ensures(return == 0)
{
  return spin(n);
}

_include_pulse(CommentInc, let ``a`` : nat = 1)
_type(comment_t, (let ``a`` = nat in ``a``))
_let(_specint comment_let(_specint x), _inline_pulse(let ``a`` = 1 in ``a``))
