#include "pal.h"

/* A tagged union's `_own` is keyed on its whole value, so it cannot be had
   back from a callee that may write the union without carrying it. (One with
   no contract at all takes it whole.) */

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };

void bless(union U *u) _ensures(1);

int call(union U *u) _requires(u->a._active) _ensures(return == _old(*u->a.p))
{
    int r = *u->a.p;
    bless(u);
    return r;
}
