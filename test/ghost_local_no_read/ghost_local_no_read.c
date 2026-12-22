#include "pal.h"
#include <stdint.h>

/* `$(x)` of a local in a `_ghost_stmt` names its value once per statement,
   without a read (#612). */

_include_pulse(H,
  ghost fn touch (x: UInt32.t) requires emp ensures emp {}
  fn use (x: UInt32.t) requires emp ensures emp {}
)

#define T1  _ghost_stmt(H.touch $(n));
#define T4  T1 T1 T1 T1
#define T16 T4 T4 T4 T4
#define T64 T16 T16 T16 T16

/* With a read per statement this took about ten times as long to check. */
void many(uint32_t x)
{
  uint32_t n = x;
  n = n / 2;
  T64 T64 T64 T64
}

/* After the loop the value is the invariant's ghost witness, which code that
   runs cannot be given; a read would have given it a runtime value. */
void use_after_loop_bad(uint32_t k)
{
  uint32_t i = 0;
  while (i < k)
    _invariant(_live(i))
    _invariant(i <= k)
  {
    i = i + 1;
  }
  _ghost_stmt(H.use $(i));
}

/* A statement's name for the value is not reused by the next one. */
void alias_bad(uint32_t v)
{
  uint32_t x = v;
  uint32_t *p = &x;
  _ghost_stmt(assert pure ($(x) == $(v) /\ $(x) == $(v)));
  *p = 3;
  _ghost_stmt(assert pure ($(x) == $(v) /\ $(x) == $(v)));
}
