#include "pal.h"
#include <stdint.h>

_refine(this.len <= this.cap)
typedef struct { uint32_t len; uint32_t cap; } buf;

void touch(buf *b) {}

void f(buf *b, int c) {
  if (c) {
    touch(b);
  }
  touch(b);
}

void g(buf *b, int c) {
  if (c) touch(b); else touch(b);
  touch(b);
}

void l(buf *b, int c) {
  for (int i = 0; i < c; i++)
    _invariant(1 == 1)
  {
    touch(b);
  }
  touch(b);
}
