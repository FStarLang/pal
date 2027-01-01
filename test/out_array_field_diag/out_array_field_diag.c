#include "pal.h"
#include <stdint.h>

struct pbox { uint32_t n; };
struct pboxes { struct pbox a[2]; };
struct two { uint32_t n; uint32_t m; };
struct mixed { uint32_t k; struct two a[2]; uint32_t j[2]; };
union either { uint32_t x; uint8_t b; };
struct eithers { union either v[2]; };

void variable_index(_out struct pboxes *p, uint32_t i)
  _requires(i < 2)
{
  p->a[i].n = 1;
  p->a[1 - i].n = 1;
}

void other_element(_out struct mixed *p)
{
  p->a[0].n = 1;
  p->a[1].n = 1;
  p->a[0].m = 1;
  p->a[1].m = 1;
}

uint32_t unwritten(void)
{
  struct pboxes p;
  p.a[0].n = 1;
  return p.a[1].n;
}

void union_member(_out struct eithers *p)
{
  p->v[0].x = 1;
  p->v[1].x = 2;
}
