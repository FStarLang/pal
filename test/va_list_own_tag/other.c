#include "pal.h"
#include <stdint.h>

/* A unit that never spells `__builtin_va_list`. */

uint32_t other_id(uint32_t x)
  _ensures(return == x)
{
  return x;
}
