#include "pal.h"

/* #625 follow-up: a tagged union's `_own` is keyed on its whole value, so it
   is carried across a write to a field of the live member that it does not
   read, and across a call that leaves the union unchanged or carries it. */

struct T { int *q; int n; };
struct A { int *p; int x; struct T t; };
struct B { long z; };
union U { struct A a; struct B b; };

int setx(union U *u) _requires(u->a._active) _ensures(u->a._active && u->a.x == 4 && return == _old(*u->a.p))
{
    u->a.x = 4;
    return *u->a.p;
}

int setn(union U *u) _requires(u->a._active) _ensures(u->a._active && return == _old(*u->a.p))
{
    u->a.t.n = 5;
    u->a.x = u->a.t.n;
    return *u->a.p;
}

int peek(const union U *u) _requires(u->a._active);

int call_peek(union U *u) _requires(u->a._active) _ensures(return == _old(*u->a.p))
{
    peek(u);
    return *u->a.p;
}

void bump(union U *u) _requires(u->a._active && _live(*u->a.p)) _ensures(u->a._active && *u->a.p == 7);

int call_bump(union U *u) _requires(u->a._active && _live(*u->a.p)) _ensures(return == 7)
{
    bump(u);
    u->a.x = 1;
    return *u->a.p;
}
