#include "pal.h"
#include <stdint.h>

/* Issue #634: a `$witness` tuple of the wrong length is reported at the call. */
_ghost_arg(uint32_t lo) _ghost_arg(uint32_t hi) _ghost_arg(uint32_t c)
void in_range(uint32_t *p)
  _requires(lo <= *p && *p <= hi && c == 0)
  _ensures(*p == _old(*p));

void pair_for_three(void)
{
  uint32_t x = 7;
  _ghost_stmt($witness (hide (3ul, 9ul)));
  in_range(&x);
}

/* A component may name a ticked implicit of the caller. */
void ticked_pair_for_three(uint32_t *p)
  _requires((bool)_inline_pulse(UInt32.v $(*p) <= $`top /\ $`top <= 9))
  _ensures(*p == _old(*p))
{
  _ghost_stmt($witness (hide (3ul, UInt32.uint_to_t $`top)));
  in_range(p);
}
