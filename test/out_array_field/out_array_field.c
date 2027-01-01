#include "pal.h"
#include <stdint.h>

/* #719: an object that holds no value yet is filled through its array fields,
   one element, or one field of an element, at a time. */
#include <stdlib.h>

struct pbox { uint32_t n; };
struct pboxes { struct pbox a[2]; };
struct two { uint32_t n; uint32_t m; };
struct mixed { uint32_t k; struct two a[2]; uint32_t j[2]; };
struct deep { struct mixed t; struct two g[2][2]; };
struct inner { struct two q; uint32_t z[2]; };
struct outer { struct inner e[2]; };

void fill(_out struct pboxes *p)
  _ensures(p->a[0].n == 1 && p->a[1].n == 2)
{
  p->a[0].n = 1;
  p->a[1].n = 2;
}

/* Any order, mixed with the other fields, and a whole element at once. */
void any_order(_out struct mixed *p)
  _ensures(p->k == 1 && p->a[0].m == 3 && p->a[1].m == 5 && p->j[1] == 7)
{
  p->a[0].n = 2;
  p->a[0].m = 3;
  p->k = 1;
  p->j[1] = 7;
  p->a[1] = (struct two){4, 5};
  p->j[0] = 6;
}

void nested(_out struct deep *p)
  _ensures(p->t.a[1].n == 3 && p->g[1][0].m == 9)
{
  p->t.k = 1;
  p->t.j[0] = 1;
  p->t.j[1] = 1;
  p->t.a[0].n = 1;
  p->t.a[0].m = 2;
  p->t.a[1].n = 3;
  p->t.a[1].m = 4;
  p->g[0][0].n = 1;
  p->g[0][0].m = 1;
  p->g[0][1] = (struct two){1, 1};
  p->g[1][0].n = 1;
  p->g[1][0].m = 9;
  p->g[1][1] = (struct two){1, 1};
}

void array_in_element(_out struct outer *p)
  _ensures(p->e[1].q.m == 4 && p->e[0].z[1] == 8)
{
  p->e[0].q.n = 1;
  p->e[0].q.m = 2;
  p->e[0].z[0] = 7;
  p->e[0].z[1] = 8;
  p->e[1].q.n = 3;
  p->e[1].q.m = 4;
  p->e[1].z[1] = 9;
  p->e[1].z[0] = 9;
}

/* What has been written can be read and written again. */
uint32_t read_back(_out struct mixed *p)
  _ensures(return == 5 && p->j[1] == 6)
{
  p->a[0].n = 5;
  p->a[0].m = p->a[0].n;
  p->a[1] = p->a[0];
  p->j[0] = p->a[1].m;
  p->j[1] = p->j[0];
  p->j[1]++;
  p->k = 0;
  return p->a[1].n;
}

/* An object left half filled goes back to being storage. */
uint32_t half_filled(_Bool c)
{
  struct mixed s;
  s.k = 1;
  s.j[0] = 2;
  s.a[0].n = 5;
  if (c)
    return s.j[0];
  return s.k;
}

uint32_t allocated(void)
  _ensures(return == 0 || return == 5)
{
  struct pboxes *s = malloc(sizeof(struct pboxes));
  if (!s)
    return 0;
  s->a[0].n = 2;
  s->a[1].n = 5;
  uint32_t r = s->a[1].n;
  free(s);
  return r;
}

void both_arms(_Bool c, _Bool d, _out struct mixed *p)
  _ensures(p->j[1] == 2 && p->a[0].m == 8)
  _ensures(p->j[0] == (c ? 1 : 3))
{
  if (c) {
    p->j[0] = 1;
    p->a[0].n = 1;
    p->a[0].m = 8;
  } else {
    p->a[0].m = 8;
    if (d)
      p->a[0].n = 2;
    else
      p->a[0].n = 3;
    p->j[0] = 3;
  }
  p->j[1] = 2;
  p->k = 1;
  p->a[1] = (struct two){0, 0};
}
