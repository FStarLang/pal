#include "pal.h"

/* Unions reached other than as a field of a parameter's struct get no
   ownership, so what reads through their members is refused. */

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };
struct Q { int kind; union U u; };
struct R { int k; struct Q s; };

struct Q gbl;
int glob(void) _requires(gbl.u.a._active && _live(*gbl.u.a.p)) _ensures(return == *gbl.u.a.p + 1) { return *gbl.u.a.p; }

int local(int *p) _requires(*p == 5) _ensures(return == 6)
{
    struct Q q;
    q.kind = 0;
    q.u.a.p = p;
    q.u.a.x = 0;
    return *q.u.a.p;
}

int deep2(const struct R *r) _requires(r->s.u.a._active && _live(*r->s.u.a.p)) _ensures(return == *r->s.u.a.p + 1) { return *r->s.u.a.p; }

int pp(struct Q *const *qq) _requires((*qq)->u.a._active && _live(*(*qq)->u.a.p)) _ensures(return == *(*qq)->u.a.p + 1) { return *(*qq)->u.a.p; }
