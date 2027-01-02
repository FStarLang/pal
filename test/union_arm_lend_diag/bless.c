#include "pal.h"

/* A callee that may write a struct holding a tagged union, without carrying
   that union's ownership, cannot give it back. (One with no contract at all
   takes it whole: `unheld.c`.) */

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };
struct Q { int kind; union U u; };

void bless_q(struct Q *r) _ensures(1);
void bless_u(union U *w) _ensures(1);

int call_q(struct Q *q) _requires(q->u.a._active) _ensures(return == _old(*q->u.a.p))
{
    int r = *q->u.a.p;
    bless_q(q);
    return r;
}

int call_u(struct Q *q) _requires(q->u.a._active) _ensures(return == _old(*q->u.a.p))
{
    int r = *q->u.a.p;
    bless_u(&q->u);
    return r;
}
