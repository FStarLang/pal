#include "pal.h"

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };

void bump(union U *u) _requires(u->a._active);

/* False: `bump` writes 7 through `u->a.p`, which is `q`. */
int caller(union U *u, int *q) _requires(u->a._active && u->a.p == q && *q == 0) _ensures(return == 0)
{
    bump(u);
    return *q;
}
