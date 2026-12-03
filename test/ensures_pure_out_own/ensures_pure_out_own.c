#include "pal.h"
#include <stdint.h>

/* A `pure (...)` ensures about an `_out` parameter states no ownership, so
   the contract must still return the parameter's ownership to the caller,
   together with the value the fact is about. */

void set_both(_out uint64_t *const lo, _out uint64_t *hi)
  _ensures(_inline_pulse(pure ($(*lo) == 1uL /\ $(*hi) == 2uL)))
{
  *lo = 1;
  *hi = 2;
}

uint64_t use(void)
  _ensures(return == 3)
{
  uint64_t a;
  uint64_t b;
  set_both(&a, &b);
  return a + b;
}
