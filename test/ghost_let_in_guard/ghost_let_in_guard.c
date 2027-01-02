#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

/* A `_ghost_stmt(let ...)` in a loop's condition is checked where it stands,
 * on every evaluation of the condition, and binds its name only there
 * (#755). Each case's `_bad` twin claims False in the same place, and must
 * fail. */

#define AT_MOST(x, n) _ghost_stmt(let h : squash (Int32.v $(x) <= n) = ())

/* Holds on every evaluation, the one that leaves the loop included. A step
 * in the body names `i` afresh. */
int32_t in_while(void)
{
  int32_t i = 0;
  while ((_ghost_stmt(let h : squash (Int32.v $(i) <= 10) = ()), i < 10))
    _invariant(_live(i) && 0 <= i && i <= 10)
  {
    _ghost_stmt(assert pure (Int32.v $(i) < 10));
    i = i + 1;
  }
  return i;
}

int32_t in_while_bad(void)
{
  int32_t i = 0;
  while ((_ghost_stmt(let u : squash False = ()), i < 10))
    _invariant(_live(i) && 0 <= i && i <= 10)
  {
    i = i + 1;
  }
  return i;
}

/* Must fail: false on the evaluation that leaves the loop. */
int32_t in_while_exit_bad(void)
{
  int32_t i = 0;
  while ((_ghost_stmt(let h : squash (Int32.v $(i) < 10) = ()), i < 10))
    _invariant(_live(i) && 0 <= i && i <= 10)
  {
    i = i + 1;
  }
  return i;
}

/* Must fail: true on entry only, and the step runs again each time round. */
int32_t in_while_entry_bad(void)
{
  int32_t i = 0;
  while ((_ghost_stmt(let h : squash (Int32.v $(i) == 0) = ()), i < 10))
    _invariant(_live(i) && 0 <= i && i <= 10)
  {
    i = i + 1;
  }
  return i;
}

/* Must fail: a step before the loop named `i`, and the condition's step names
 * it again where it runs, so `i == 0` is false from the second evaluation on. */
int32_t decl_named_bad(void)
{
  int32_t i = 0;
  int32_t n = (_ghost_stmt(assert (pure (Int32.v $(i) == 0))), 10);
  while ((_ghost_stmt(let h : squash (Int32.v $(i) == 0) = ()), i < n))
    _invariant(_live(i) && _live(n) && 0 <= i && i <= n && n == 10)
  {
    i = i + 1;
  }
  return i;
}

/* Two steps in one evaluation, with a store between them: the second names
 * `i` after the store. */
int32_t within_restore(void)
{
  int32_t i = 0;
  int32_t k = 0;
  while ((_ghost_stmt(assert (pure (Int32.v $(i) == 0))), (i = 10) > 0)
         && (_ghost_stmt(let h : squash (Int32.v $(i) == 10) = ()), (i = 0) == 0)
         && k < 3)
    _invariant(_live(i) && _live(k) && i == 0 && 0 <= k && k <= 3)
  {
    k = k + 1;
  }
  return i;
}

/* Must fail: `i` is 10 at the second step, not 0. */
int32_t within_restore_bad(void)
{
  int32_t i = 0;
  int32_t k = 0;
  while ((_ghost_stmt(assert (pure (Int32.v $(i) == 0))), (i = 10) > 0)
         && (_ghost_stmt(let h : squash (Int32.v $(i) == 0) = ()), (i = 0) == 0)
         && k < 3)
    _invariant(_live(i) && _live(k) && i == 0 && 0 <= k && k <= 3)
  {
    k = k + 1;
  }
  return i;
}

/* Must fail: the name is bound in the condition, not in the body. */
int32_t scope_bad(void)
{
  int32_t i = 0;
  while ((_ghost_stmt(let h : squash (Int32.v $(i) < 10) = ()), i < 10))
    _invariant(_live(i) && 0 <= i && i <= 10)
  {
    _ghost_stmt(let k : squash (Int32.v $(i) < 10) = h);
    i = i + 1;
  }
  return i;
}

/* The right operand of `&&` runs only where the left one holds. */
int32_t in_and(int32_t n)
  _requires(n >= 0 && n < 10)
{
  int32_t i = 0;
  while (i < n && (_ghost_stmt(let h : squash (Int32.v $(i) < Int32.v $(n)) = ()), true))
    _invariant(_live(i) && 0 <= i && i <= n)
  {
    i = i + 1;
  }
  return i;
}

int32_t in_and_bad(int32_t n)
  _requires(n >= 0 && n < 10)
{
  int32_t i = 0;
  while (i < n && (_ghost_stmt(let u : squash False = ()), true))
    _invariant(_live(i) && 0 <= i && i <= n)
  {
    i = i + 1;
  }
  return i;
}

/* The right operand of `||` runs only where the left one fails. */
int32_t in_or(int32_t n)
  _requires(n >= 0 && n < 10)
{
  int32_t i = 0;
  while (i + 1 < n || (_ghost_stmt(let h : squash (Int32.v $(i) + 1 >= Int32.v $(n)) = ()), i < n))
    _invariant(_live(i) && 0 <= i && i <= n)
  {
    i = i + 1;
  }
  return i;
}

int32_t in_or_bad(int32_t n)
  _requires(n >= 0 && n < 10)
{
  int32_t i = 0;
  while (i + 1 < n || (_ghost_stmt(let u : squash False = ()), i < n))
    _invariant(_live(i) && 0 <= i && i <= n)
  {
    i = i + 1;
  }
  return i;
}

/* An arm of `?:` runs only where the test chose it. */
int32_t in_cond(int32_t n, bool up)
  _requires(n >= 0 && n < 10)
{
  int32_t i = 0;
  while (up ? (_ghost_stmt(let h : squash (Int32.v $(i) <= Int32.v $(n)) = ()), i < n) : false)
    _invariant(_live(i) && 0 <= i && i <= n)
  {
    i = i + 1;
  }
  return i;
}

int32_t in_cond_bad(int32_t n, bool up)
  _requires(n >= 0 && n < 10)
{
  int32_t i = 0;
  while (up ? (_ghost_stmt(let u : squash False = ()), i < n) : false)
    _invariant(_live(i) && 0 <= i && i <= n)
  {
    i = i + 1;
  }
  return i;
}

/* A `for` condition, the step spelled through a macro. */
int32_t in_for(void)
{
  int32_t i;
  for (i = 0; (AT_MOST(i, 3), i < 3); i++)
    _invariant(_live(i) && 0 <= i && i <= 3)
  {
  }
  return i;
}

int32_t in_for_bad(void)
{
  int32_t i;
  for (i = 0; (_ghost_stmt(let u : squash False = ()), i < 3); i++)
    _invariant(_live(i) && 0 <= i && i <= 3)
  {
  }
  return i;
}

/* A `do`/`while` whose body has a `continue` keeps its condition in the
 * loop's head. */
int32_t in_do_continue(void)
{
  int32_t i = 0;
  do
    _invariant(_live(i) && 0 <= i && i <= 3)
  {
    if (i < 3)
      i = i + 1;
    if (i < 2)
      continue;
  } while ((_ghost_stmt(let h : squash (Int32.v $(i) <= 3) = ()), i < 3));
  return i;
}

int32_t in_do_continue_bad(void)
{
  int32_t i = 0;
  do
    _invariant(_live(i) && 0 <= i && i <= 3)
  {
    if (i < 3)
      i = i + 1;
    if (i < 2)
      continue;
  } while ((_ghost_stmt(let u : squash False = ()), i < 3));
  return i;
}

/* A condition that reads through a pointer is a block of its own. */
struct box { int32_t n; };

int32_t in_field(struct box *b)
  _requires(b->n >= 0 && b->n < 10)
  _ensures(_live(*b))
{
  int32_t i = 0;
  while ((_ghost_stmt(let h : squash (Int32.v $(i) <= Int32.v $(b->n)) = ()), i < b->n))
    _invariant(_live(i) && _live(*b) && 0 <= i && i <= b->n && b->n < 10)
  {
    i = i + 1;
  }
  return i;
}

int32_t in_field_bad(struct box *b)
  _requires(b->n >= 0 && b->n < 10)
  _ensures(_live(*b))
{
  int32_t i = 0;
  while ((_ghost_stmt(let u : squash False = ()), i < b->n))
    _invariant(_live(i) && _live(*b) && 0 <= i && i <= b->n && b->n < 10)
  {
    i = i + 1;
  }
  return i;
}

/* The inner condition names `i` afresh, after the outer one has. */
int32_t in_nested(void)
{
  int32_t i = 0;
  int32_t j = 0;
  while ((_ghost_stmt(let h : squash (Int32.v $(i) <= 3) = ()), i < 3))
    _invariant(_live(i) && _live(j) && 0 <= i && i <= 3)
  {
    j = 0;
    while ((_ghost_stmt(let k : squash (Int32.v $(i) < 3 /\ Int32.v $(j) <= 2) = ()), j < 2))
      _invariant(_live(i) && _live(j) && 0 <= i && i < 3 && 0 <= j && j <= 2)
    {
      j = j + 1;
    }
    i = i + 1;
  }
  return i;
}

int32_t in_nested_bad(void)
{
  int32_t i = 0;
  int32_t j = 0;
  while ((_ghost_stmt(let h : squash (Int32.v $(i) <= 3) = ()), i < 3))
    _invariant(_live(i) && _live(j) && 0 <= i && i <= 3)
  {
    j = 0;
    while ((_ghost_stmt(let u : squash False = ()), j < 2))
      _invariant(_live(i) && _live(j) && 0 <= i && i < 3 && 0 <= j && j <= 2)
    {
      j = j + 1;
    }
    i = i + 1;
  }
  return i;
}
