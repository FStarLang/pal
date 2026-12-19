#include "pal.h"
#include <stdlib.h>
#include <string.h>

static void zero(_array char *a, size_t n)
  _requires(a._length == n)
  _ensures(a._length == n)
{
  for (size_t i = 0; i < n; i++)
    _invariant(i <= n && a._length == n)
  {
    a[i] = 0;
  }
}

static void fill(_out _array char *a, size_t n)
  _requires(a._length == n)
  _ensures(a._length == n)
{
  for (size_t i = 0; i < n; i++)
    _invariant(i <= n && a._length == n)
    _invariant(_forall(size_t j, j < i ==> a[j] == 0))
  {
    a[i] = 0;
  }
}

void f(size_t n)
  _requires(n < 1000000)
{
  _array char *buf = calloc(n + 1, sizeof(char));
  if (buf == NULL) return;
  zero(buf, n + 1);
  buf[n] = 0;
  free(buf);
}

void f_out(size_t n)
  _requires(n < 1000000)
{
  _array char *buf = malloc(n + 1);
  if (buf == NULL) return;
  fill(buf, n + 1);
  buf[n] = 1;
  char c = buf[0];
  free(buf);
}

void f_memset(size_t n)
  _requires(n < 1000000)
{
  _array char *buf = malloc(n + 1);
  if (buf == NULL) return;
  memset(buf, 0, (n + 1) * sizeof(char));
  zero(buf, n + 1);
  buf[n] = 0;
  free(buf);
}
