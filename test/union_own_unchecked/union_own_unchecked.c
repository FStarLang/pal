#include "pal.h"

/* #625: a function with no contract keeps what it is handed only as far as
   C's `const` does. Handed a tagged union, or a struct holding one, through a
   pointer (to `const` or not) or by value, it may still write what the live
   member owns, so it takes that union's ownership whole and gives back a
   fresh one, as it does a struct's `_own`, however the union reaches it. */

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };
struct Q { int kind; union U u; };
struct R { int k; struct Q q; };
union W { struct Q q; long z; };

int peek_q(const struct Q *q);
int peek_u(const union U *u);
void wr_u(union U *u);
void wrn_q(_nullable struct Q *q);
int peekv_u(union U u);
int peekv_q(struct Q q);
int peek_r(const struct R *r);
int peek_rn(_nullable const struct R *r);
int peek_w(const union W *w);
int peekv_w(union W w);

/* A caller that holds the ownership whole hands it over and gets a fresh
   one back, which it may read through. */
int keep_um(union U *u) _requires(u->a._active && _live(*u->a.p)) _ensures(return == 0)
{
    peek_u(u);
    return 0;
}
int keep_qm(struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(q->u.a._active)
{
    peek_q(q);
    return *q->u.a.p;
}

/* The same through a `_nullable` parameter, under its guard. */
int peek_qn(_nullable const struct Q *q);
int keep_qn(struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(return == 0)
{
    peek_qn(q);
    return 0;
}
int keep_wn(struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(return == 0)
{
    wrn_q(q);
    return 0;
}

/* And through a pointer to non-`const`. */
int keep_w(union U *u) _requires(u->a._active && _live(*u->a.p)) _ensures(return == 0)
{
    wr_u(u);
    return 0;
}

/* A union whose live member owns nothing has nothing to hand over, however
   the union is passed. */
int b_u(const union U *u) _requires(u->b._active) { return peek_u(u); }
int lb_u(void) { union U u; u.b.z = 0; return peek_u(&u); }
int lb_w(void) { union U u; u.b.z = 0; wr_u(&u); return 0; }
int lb_v(void) { union U u; u.b.z = 0; return peekv_u(u); }
int pb_v(const union U *u) _requires(u->b._active) { return peekv_u(*u); }
int pb_w(struct Q *q) _requires(q->u.b._active) { wrn_q(q); return 0; }
/* Or that is further down: a field of a field, or behind a union member
   that is not the live one. */
int pn_r(const struct R *r) _requires(r->q.u.b._active) { return peek_r(r); }
int pn_rn(const struct R *r) _requires(r->q.u.b._active) { return peek_rn(r); }
int lz_w(void) { union W w; w.z = 0; return peek_w(&w); }
int lz_v(void) { union W w; w.z = 0; return peekv_w(w); }

/* Must fail: a function holding the union to read cannot make the call,
   whether it passes it through a local alias or through a function pointer.
   One holding it whole gets back a fresh ownership that says nothing of
   `*p`, whether it passes the union by pointer or by value. */
int alias_bad(const struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    const struct Q *c = q;
    peek_q(c);
    return *q->u.a.p;
}
int aliasu_bad(const struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    const union U *w = &q->u;
    peek_u(w);
    return *q->u.a.p;
}
int malias_bad(struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    struct Q *c = q;
    peek_q(c);
    return *q->u.a.p;
}
int fnptr_bad(const struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    int (*fp)(const struct Q *) = peek_q;
    fp(q);
    return *q->u.a.p;
}
int ualias_bad(const union U *u) _requires(u->a._active && *u->a.p == 7) _ensures(return == 7)
{
    const union U *w = u;
    peek_u(w);
    return *u->a.p;
}
int via_qm_bad(struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    peek_q(q);
    return *q->u.a.p;
}
int via_qn_bad(struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    peek_qn(q);
    return *q->u.a.p;
}
int keep_w_bad(union U *u) _requires(u->a._active && *u->a.p == 7) _ensures(return == 7)
{
    wr_u(u);
    return *u->a.p;
}
int byval_u_bad(union U *u) _requires(u->a._active && *u->a.p == 7) _ensures(return == 7)
{
    peekv_u(*u);
    return *u->a.p;
}
int byval_q_bad(struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7 && *q->u.a.p == 7)
{
    peekv_q(*q);
    return *q->u.a.p;
}
/* A copy one level down, handed over through a function pointer: the
   callee takes the union's ownership with the copy and keeps it. */
int fp_nest_bad(struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    struct R r;
    r.k = 0;
    r.q = *q;
    int (*fp)(const struct R *) = peek_r;
    fp(&r);
    return *q->u.a.p;
}
