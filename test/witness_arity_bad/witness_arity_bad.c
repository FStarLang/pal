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

/* Char and string literals in a `pure` are not ticked implicits: `is_a` has
   none, so a `$witness` before a call to it is refused. */
void is_a(uint32_t *p)
  _requires((bool)_inline_pulse(FStar.Char.int_of_char 'a' == 97 /\ '\'' <> 'a' /\ "'b" <> ""))
  _ensures(*p == _old(*p));

void stray_witness(uint32_t *p)
  _requires((bool)_inline_pulse(true))
  _ensures(*p == _old(*p))
{
  _ghost_stmt($witness (hide 5));
  is_a(p);
}
