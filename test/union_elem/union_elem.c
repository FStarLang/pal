#include "pal.h"
#include <stdint.h>

// A union is an array element like a struct is: an array of them inside a
// struct is filled, opened and closed one union at a time.
struct pbox { uint32_t n; };
union either { struct pbox d; uint32_t z; };
struct eithers { union either e[2]; uint32_t k; };
struct tagged { uint32_t tag; union either u; };
struct nested { struct eithers g[2]; struct tagged t[3]; };

void set_other(struct eithers *p)
  _ensures(p->e[0].z._active && p->e[0].z == 100)
{
  p->e[0].z = 100;
}

uint32_t get(const struct eithers *p)
  _requires(p->e[1].z._active)
  _ensures(return == p->e[1].z)
{
  return p->e[1].z;
}

void keeps_rest(struct eithers *p, uint32_t i)
  _requires(i < 2)
  _requires(p->e[i].d._active)
  _ensures(p->e[i].d._active && p->e[i].d.n == 7)
{
  p->e[i].d.n = 7;
  p->e[1 - i].z = 1;
  p->k = 3;
  _assert(p->e[i].d.n == 7);
}

// The same element is opened again after a write to it, so which member is
// live has to be read back out of the array.
uint32_t local(void)
  _ensures(return == 5)
{
  struct eithers s = {{{.z = 1}, {.z = 2}}, 9};
  s.e[0].z = 3;
  _assert(s.e[0].z == 3);
  uint32_t a = s.e[0].z;
  uint32_t b = s.e[1].z;
  return a + b;
}

void copied(struct eithers *p)
{
  union either v;
  v.z = 3;
  p->e[1] = v;
  _assert(p->e[1].z == 3);
}

void deep(struct nested *p)
  _ensures(p->g[1].e[0].z == 4)
{
  p->g[1].e[0].z = 4;
  p->t[2].u.z = 6;
  p->t[2].tag = 1;
  uint32_t q = p->g[1].e[0].z;
  uint32_t r = p->t[2].u.z;
  _assert(q == 4 && r == 6);
}

union _overlay word { uint32_t w; uint8_t b[4]; };
struct words { union word e[2]; };

void overlay(struct words *p)
  _ensures(p->e[0].w == 100)
{
  p->e[0].w = 100;
  uint32_t x = p->e[0].w;
  _assert(x == 100);
}
