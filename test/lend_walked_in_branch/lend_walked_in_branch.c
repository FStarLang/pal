#include "pal.h"
#include <stddef.h>
#include <stdint.h>

static void wr(_array char *dst)
  _requires(dst._length >= 1);

static void wr_keep(_array char *dst)
  _requires(dst._length >= 1)
  _ensures(dst._length == _old(dst._length));

static int rd(_array const char *p)
  _requires(p._length >= 1);

void g6(_array char *s, size_t off, int c)
  _requires(off < s._length && s._length <= 1000000000)
{
  char *q = s + off;
  if (c) {
    wr(q);
  }
}

void g7(_array char *s, size_t off, int c)
  _requires(off < s._length && s._length <= 1000000000)
{
  char *q = s + off;
  if (c) {
    wr_keep(q);
  } else {
    rd(q);
  }
  wr(q);
}

/* Lent while still at the array's base: the part the caller keeps is at the
   same address as the part it lends. */
void g8(_array char *s)
  _requires(2 <= s._length && s._length <= 1000000000)
{
  char *q = s;
  wr_keep(q);
  q++;
  wr_keep(q);
}
