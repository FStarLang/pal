#include "pal.h"
#include <stdint.h>

struct w { uint32_t x; uint8_t arr[4]; };
struct r { uint32_t n; struct w c[2]; };

void fill(_array uint8_t *a, uint32_t n)
  _requires(a._length == n)
  _ensures(a._length == n)
{
  for (uint32_t i = 0; i < n; i++)
    _invariant(_live(i) && i <= n && a._length == n)
  {
    a[i] = 0;
  }
}

void call(struct r *p) {
  fill(p->c[0].arr, 4);
  fill(p->c[1].arr, 4);
}

uint8_t first(const _array uint8_t *a, uint32_t n)
  _requires(a._length == n && n > 0)
{
  return a[0];
}

uint8_t read_elem(const struct r *p) {
  return first(p->c[1].arr, 4);
}

void var_index(struct r *p, uint32_t i)
  _requires(i < 2)
{
  fill(p->c[i].arr, 4);
}

struct s { uint32_t k; struct w inner; };

void no_index(struct s *q) {
  fill(q->inner.arr, 4);
}

void local(void) {
  struct w ws[2] = {0};
  fill(ws[1].arr, 4);
}
