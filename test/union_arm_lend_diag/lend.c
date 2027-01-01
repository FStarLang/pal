#include "pal.h"

/* #625: a body that needs a union member's ownership its contract does not
   name is refused, with the target to name. */

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };
struct Q { int kind; union U u; };

int get(const struct A *a) { return *a->p; }

/* The issue's `g`, as written. */
int g(const union U *u) _requires(u->a._active) { return get(&u->a); }

/* The same for a union that is a field of a struct. */
int fq(const struct Q *q) _requires(q->u.a._active) { return *q->u.a.p; }
int gq(const struct Q *q) _requires(q->u.a._active) { return get(&q->u.a); }
