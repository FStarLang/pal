#include "pal.h"
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

/* C evaluates the operand of a compound assignment, `++` or `--` once. */

struct s { int32_t a; int32_t b; };
struct buf { int32_t v[4]; int32_t n; };

void subscript(_array int32_t *a)
  _requires(a._length == 4 && a[1] == 0)
  _preserves(a._length == 4)
{
  int32_t i = 1;
  a[i++] += 2;
  _assert(i == 2);
  _assert(a[1] == 2);
  a[--i]++;
  _assert(i == 1);
  _assert(a[1] == 3);
}

void narrow(_array uint8_t *a)
  _requires(a._length == 4 && a[0] == 1)
  _preserves(a._length == 4)
{
  uint32_t i = 0;
  a[i++] += 2;
  _assert(i == 1);
  _assert(a[0] == 3);
}

void cursor(_array int32_t *a)
  _requires(a._length == 4 && a[0] == 1 && a[1] == 1 && a[2] == 1)
  _preserves(a._length == 4)
  _ensures(a[0] == 3 && a[1] == 2 && a[2] == 6)
{
  int32_t *p = a;
  *p++ += 2;
  (*p++)++;
  *p *= 6;
}

void before_step(_array int32_t *a)
  _requires(a._length == 4 && a[1] == 1)
  _preserves(a._length == 4)
  _ensures(a[1] == 3)
{
  int32_t *p = a;
  *++p += 2;
}

void member_of_moved(void)
{
  struct s *p = calloc(4, sizeof(struct s));
  if (!p)
    return;
  int32_t i = 0;
  (p + i++)->b += 2;
  _assert(i == 1);
  _assert(p[0].b == 2);
  free(p);
}

void push(struct buf *s)
  _requires(s->n == 0 && s->v[0] == 1)
  _ensures(s->n == 1 && s->v[0] == 3)
{
  s->v[s->n++] += 2;
}

int32_t take(int32_t *p)
  _requires(*p < 100)
  _ensures(*p == _old(*p) + 1 && return == _old(*p))
{
  return (*p)++;
}

void by_call(void)
{
  int32_t a[2] = {1, 1};
  int32_t i = 0;
  a[take(&i)] *= 5;
  _assert(i == 1);
  _assert(a[0] == 5);
}

int32_t *counted(struct s *s)
  _requires(s->a < 100)
  _ensures(return == &s->b)
  _ensures(s->b == _old(s->b) && s->a == _old(s->a) + 1)
{
  s->a++;
  return &s->b;
}

void by_getter(struct s *s)
  _requires(s->a == 1 && s->b == 1)
  _ensures(s->a == 2 && s->b == 3)
{
  *counted(s) += 2;
}

/* Wherever the expression stands, as long as it is evaluated. */

int32_t returned(_array int32_t *a)
  _requires(a._length == 4 && a[0] == 1)
  _preserves(a._length == 4)
  _ensures(return == 3)
{
  int32_t i = 0;
  return a[i++] += 2;
}

void declared(void)
{
  int32_t a[2] = {1, 1};
  int32_t i = 0;
  int32_t x = i++, y = (a[i++] += 2);
  _assert(x == 0);
  _assert(y == 3);
  _assert(i == 2);
  _assert(a[1] == 3);
}

void tested(void)
{
  int32_t a[2] = {1, 1};
  int32_t i = 0;
  if ((a[i++] += 2) == 3)
    _assert(i == 1);
  else
    _assert(false);
  switch (a[i++] += 4) {
  case 5:
    _assert(i == 2);
    break;
  default:
    _assert(false);
  }
}

void repeated(_array int32_t *a)
  _requires(a._length == 4)
  _preserves(a._length == 4)
{
  uint32_t i = 0;
  while (i < 4)
    _invariant(_live(i) && i <= 4 && a._length == 4)
  {
    a[i++] &= 1;
  }
  _assert(i == 4);
  for (uint32_t k = 0; k < 4; a[k++] &= 1)
    _invariant(_live(k) && k <= 4 && a._length == 4)
  {
  }
}
