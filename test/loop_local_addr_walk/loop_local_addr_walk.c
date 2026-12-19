#include "pal.h"
#include <stddef.h>
#include <stdint.h>

static size_t peek(_array const char *p, char *out)
  _requires(p._length >= 1)
  _ensures(return < p._length);

static void walk(_array char *s, size_t n)
  _requires(n < s._length && s._length <= 1000000000)
{
  const char *p = s;
  char *q = s;
  while ((size_t)(p - s) < n)
    _invariant(q - s <= p - s && p - s <= n && s._length == _old(s._length))
  {
    if (*p == '&') {
      char v = 0;
      size_t a = 0;
      a = peek(p, &v);
      if (a != 0) { *q = v; ++q; ++p; }
      else        { ++p; ++q; }
    } else {
      *q = *p; ++p; ++q;
    }
  }
}
