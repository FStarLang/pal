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
