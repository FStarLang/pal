#include "pal.h"

/* #625: lending the `_owning` member of an overlay union hands the callee the
   union's ownership as the member's, and takes it back after the call. */

struct A { int *p; int x; };
struct B { long z; };
union _overlay V { _owning struct A a; struct B b; };

int get(const struct A *a) _ensures(return == *a->p) { return *a->p; }
void set3(struct A *a) _ensures(*a->p == 3) { *a->p = 3; }
void setx(struct A *a) _ensures(*a->p == _old(*a->p)) { a->x = 1; }

/* The issue's `g`: a read-only union, lent to a read-only callee. */
int g(const union V *u) _requires(u->a._active) _ensures(return == *u->a.p) { return get(&u->a); }

#define ARM(u) (&(u)->a)
int g_named(const union V *u) _requires(u->a._active && _live(*u->a.p)) { return get(ARM(u)); }

/* A union the function may write, lent read-only, then read again. */
int gm(union V *u) _requires(u->a._active) _ensures(return == *u->a.p)
{
    get(&u->a);
    return *u->a.p;
}

/* Callees that write through the member's pointer, or the member itself. */
void sm(union V *u) _requires(u->a._active) _ensures(*u->a.p == 3) { set3(&u->a); }
int smx(union V *u) _requires(u->a._active) _ensures(return == *u->a.p)
{
    setx(&(*u).a);
    return *u->a.p;
}

/* Several owned pointers, one of them reached through another. */
struct C { int *p; unsigned *q; int **pp; };
union _overlay W { _owning struct C c; struct B b; };
int sum2(const struct C *c) _requires(*c->p == 1 && *c->q == 2) _ensures(return == 3) { return *c->p + (int)*c->q; }
int gw(const union W *w) _requires(w->c._active && *w->c.p == 1 && *w->c.q == 2) _ensures(return == 3)
{
    return sum2(&w->c);
}
int deep2(const struct C *c) { return **c->pp; }
int gw2(const union W *w) _requires(w->c._active) { return deep2(&w->c); }

/* An owned struct: a union the function may write lends it whole. */
struct ctx { int count; };
struct P { struct ctx *ctx; int seq; };
union _overlay R { _owning struct P params; struct B b; };
int get_count(const struct P *p) _ensures(return == p->ctx->count) { return p->ctx->count; }
int peek(union R *r) _requires(r->params._active) _ensures(return == r->params.ctx->count)
{
    return get_count(&r->params);
}

/* Must fail: each claims something false. */
int g_bad(const union V *u) _requires(u->a._active) _ensures(return == *u->a.p + 1) { return get(&u->a); }
void sm_bad(union V *u) _requires(u->a._active && *u->a.p == 1) _ensures(*u->a.p == 1) { set3(&u->a); }
int gw_bad(const union W *w) _requires(w->c._active && *w->c.p == 1 && *w->c.q == 2) _ensures(return == 4)
{
    return sum2(&w->c);
}
int peek_bad(union R *r) _requires(r->params._active) _ensures(return == r->params.ctx->count + 1)
{
    return get_count(&r->params);
}
