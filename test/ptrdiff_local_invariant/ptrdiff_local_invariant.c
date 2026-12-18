#include "pal.h"
#include <stddef.h>
#include <stdint.h>

static size_t g(_array const char *p)
  _requires(p._length >= 4 && p._length <= 1000)
  _ensures(return == 3)
{
  const char *q = p + 3;
  ptrdiff_t d = q - p;
  --q;
  while (q - p > 1)
    _invariant(q - p >= 1 && q - p < p._length)
    _invariant(d == 3)
  {
    --q;
  }
  return (size_t)d;
}
