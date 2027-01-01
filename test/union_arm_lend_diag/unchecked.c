#include "pal.h"

/* A function with no contract may write what a union member owns even
   through a pointer to `const`, which C allows, so it takes that ownership
   whole: a caller that holds it only to read cannot hand it the union. */

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };
struct Q { int kind; union U u; };

int peek_q(const struct Q *q);
int peek_u(const union U *u);

int via_u_bad(const union U *u) _requires(u->a._active && *u->a.p == 7) _ensures(return == 7 && *u->a.p == 7)
{
    peek_u(u);
    return *u->a.p;
}

int via_q_bad(const struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7 && *q->u.a.p == 7)
{
    peek_q(q);
    return *q->u.a.p;
}

int keep_u(const union U *u) _requires(u->a._active && _live(*u->a.p)) _ensures(return == u->a.x)
{
    peek_u(u);
    return u->a.x;
}

int via_qu_bad(const struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    peek_u(&q->u);
    return *q->u.a.p;
}

/* A callee that carries one union field's ownership but not the other's. */
struct Q2 { union U u; union U w; };
void setu(struct Q2 *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(q->u.a._active && *q->u.a.p == 3);
int two(struct Q2 *q) _requires(q->u.a._active && q->w.a._active && _live(*q->u.a.p) && _live(*q->w.a.p)) _ensures(return == 3)
{
    setu(q);
    return *q->u.a.p;
}
