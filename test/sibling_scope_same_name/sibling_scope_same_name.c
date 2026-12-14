#include <stddef.h>
#include "pal.h"

size_t blocks(size_t n)
_requires(n < 1000)
{
  size_t c = 0;
  { size_t i = n; c = i; }
  { size_t i = n; c = i; }
  return c;
}

size_t count_twice(size_t n)
_requires(n < 1000)
{
  size_t c = 0;
  for (size_t i = 0; i < n; i++)
    _invariant(i <= n && c == i)
  { c++; }
  for (size_t i = 0; i < n; i++)
    _invariant(i <= n && c == n + i)
  { c++; }
  return c;
}
