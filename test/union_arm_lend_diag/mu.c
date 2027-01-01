#include "pal.h"

/* A non-`const` union parameter holds the union's ownership only where its
   contract names what the live member owns, so `m_u` and `m_q` cannot hand
   the union to a function with no contract, which may write `*u->a.p`. A
   struct parameter always holds its own, so the struct version verifies.
   Main verifies these, and with them the callers below, each of which keeps
   `x`, or `*x`, across a call that writes it: each `_ensures` is false. */

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };
struct Q { int kind; union U u; };

int peek_u(const union U *u);
int peek_q(const struct Q *q);

void m_u(union U *u) _requires(u->a._active) { peek_u(u); }
void m_q(struct Q *q) { peek_q(q); }

int lx_mu_bad(void) _ensures(return == 7)
{
    int x = 7;
    union U u;
    u.a.p = &x;
    u.a.x = 0;
    m_u(&u);
    return x;
}
int px_mu_bad(union U *u, int *x) _requires(u->a._active && u->a.p == x && *x == 7) _ensures(return == 7)
{
    m_u(u);
    return *x;
}
int px_mq_bad(struct Q *q, int *x) _requires(q->u.a._active && q->u.a.p == x && *x == 7) _ensures(return == 7)
{
    m_q(q);
    return *x;
}
