#include "pal.h"
#include <stdint.h>

struct pbox { uint32_t n; };
struct pboxes { struct pbox a[2]; };
struct two { uint32_t n; uint32_t m; };
struct mixed { uint32_t k; struct two a[2]; uint32_t j[2]; };

void wrong_value(_out struct pboxes *p)
  _ensures(p->a[1].n == 3)
{
  p->a[0].n = 1;
  p->a[1].n = 2;
}

void swapped(_out struct mixed *p)
  _ensures(p->a[0].n == 2)
{
  p->k = 0;
  p->j[0] = 0;
  p->j[1] = 0;
  p->a[0].n = 1;
  p->a[0].m = 2;
  p->a[1].n = 2;
  p->a[1].m = 1;
}

void one_arm(_Bool c, _out struct pboxes *p)
  _ensures(p->a[0].n == 1)
{
  if (c)
    p->a[0].n = 1;
  else
    p->a[0].n = 3;
  p->a[1].n = 2;
}

/* Element 1 may be the one read, and it holds nothing. */
uint32_t read_unwritten(uint32_t i)
  _requires(i < 2)
{
  struct mixed s;
  s.j[0] = 1;
  return s.j[i];
}
