#include "pal.h"
#include <stdint.h>

/* A `_ghost_stmt(let ...)` in a `for` increment, a `do`/`while` condition and a
 * `switch`'s controlling expression is checked where it stands (#755). None of
 * them is folded into a loop's head; this keeps them checked if one comes to be,
 * as a `do`/`while` condition does when the body has a `continue`. Each step
 * claims what is false there, and must fail. */

/* False only on the increment a `continue` runs. */
int32_t for_incr_continue_bad(int32_t n)
  _requires(n >= 0 && n < 10)
{
  int32_t s = 0;
  int32_t i;
  for (i = 0; i < n; (_ghost_stmt(let h : squash (Int32.v $(i) <> 1) = ()), i++))
    _invariant(_live(i) && _live(s) && 0 <= i && i <= n)
  {
    if (i == 1)
      continue;
    s = i;
  }
  return s;
}

/* A `do`/`while` with no `continue` tests its condition at the end of the
 * body; false on the first evaluation, where `i` is 1. */
int32_t do_cond_bad(void)
{
  int32_t i = 0;
  do
    _invariant(_live(i) && 0 <= i && i <= 3)
  {
    if (i < 3)
      i = i + 1;
  } while ((_ghost_stmt(let h : squash (Int32.v $(i) >= 2) = ()), i < 3));
  return i;
}

/* No `_requires` says `x > 0`. */
int32_t switch_bad(int32_t x)
{
  int32_t r = 0;
  switch ((_ghost_stmt(let h : squash (Int32.v $(x) > 0) = ()), x)) {
  case 1:
    r = 1;
    break;
  default:
    r = 2;
    break;
  }
  return r;
}
