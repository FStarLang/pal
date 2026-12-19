#include "pal.h"
#include <stdlib.h>

static void touch(_array char *a, size_t n)
  _requires(a._length == n && n > 0)
  _ensures(a._length == n)
{
  a[0] = 1;
}

void g(size_t n)
  _requires(n > 0 && n < 1000000)
{
  _array char *buf = calloc(n, sizeof(char));
  if (buf == NULL) return;
  buf[0] = 7;
  touch(buf, n);
  free(buf);
}
