#include "pal.h"

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };
struct Q { int kind; union U u; };

int fq(const struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(return == *q->u.a.p);
