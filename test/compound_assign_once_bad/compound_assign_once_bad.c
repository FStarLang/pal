#include "pal.h"
#include <stdint.h>

struct buf { int32_t v[4]; int32_t n; };

int32_t twice_subscript(void)
  _ensures(return == 2)
{
  int32_t a[4] = {1, 1, 1, 1};
  int32_t i = 0;
  a[i++] += 2;
  return i;
}

int32_t twice_step(void)
  _ensures(return == 2)
{
  int32_t a[4] = {1, 1, 1, 1};
  int32_t i = 0;
  a[i++]++;
  return i;
}

void wrong_element(_array int32_t *a)
  _requires(a._length == 4 && a[0] == 1 && a[1] == 1)
  _preserves(a._length == 4)
  _ensures(a[1] == 3)
{
  int32_t *p = a;
  *p++ += 2;
}

void twice_member(struct buf *s)
  _requires(s->n == 0 && s->v[0] == 1)
  _ensures(s->n == 2)
{
  s->v[s->n++] += 2;
}
