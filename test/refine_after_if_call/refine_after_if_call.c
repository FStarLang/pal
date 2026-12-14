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

/* What an arm computes survives the join too. */
int h(buf *b, int c)
  _ensures(return == 5 || return == 7)
{
  int x;
  if (c) {
    touch(b);
    x = 5;
  } else {
    x = 7;
  }
  touch(b);
  return x;
}

/* An arm that writes the struct re-establishes the refinement itself. */
void w(buf *b, int c) {
  if (c) {
    b->len = 0;
  }
  touch(b);
}

/* An arm that returns does not reach the join. */
int r(buf *b, int c) {
  if (c) {
    touch(b);
    return 1;
  }
  touch(b);
  return 0;
}

void nested(buf *b, int c, int d) {
  if (c) {
    if (d) touch(b);
    touch(b);
  }
  touch(b);
}

void brk(buf *b, int c) {
  for (int i = 0; i < c; i++)
    _invariant(1 == 1)
  {
    if (i == 3) {
      touch(b);
      break;
    }
    touch(b);
  }
  touch(b);
}
