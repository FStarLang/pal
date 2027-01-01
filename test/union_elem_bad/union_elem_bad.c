#include "pal.h"
#include <stdint.h>

struct pbox { uint32_t n; };
union either { struct pbox d; uint32_t z; };
struct eithers { union either e[2]; };

// Every function here makes a false claim about an array of unions.
void wrong_value(struct eithers *p)
  _ensures(p->e[0].z == 101)
{
  p->e[0].z = 100;
}

void wrong_member(struct eithers *p)
  _ensures(p->e[0].d._active)
{
  p->e[0].z = 100;
}

uint32_t not_live(const struct eithers *p)
{
  return p->e[1].z;
}

void other_changed(struct eithers *p)
  _requires(p->e[1].z._active && p->e[1].z == 2)
{
  p->e[1].z = 3;
  _assert(p->e[1].z == 2);
}

void out_of_bounds(struct eithers *p, uint32_t i)
{
  p->e[i].z = 1;
}

union _overlay word { uint32_t w; uint8_t b[4]; };
struct words { union word e[2]; };

void overlay_stale(struct words *p)
  _requires(p->e[0].w == 1)
{
  p->e[0].w = 2;
  _assert(p->e[0].w == 1);
}
