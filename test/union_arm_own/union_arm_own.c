#include "pal.h"

/* #625: the live member of a tagged union owns what its pointers reach, for a
   function whose contract names such a target. */

struct T { int v; int w; int arr[4]; };
struct A { int *p; struct T *s; };
struct B { long z; };
union U { struct A a; struct B b; };
struct Q { int kind; union U u; };

int get(const struct A *a) { return *a->p; }

int f(const union U *u) _requires(u->a._active) _ensures(return == *u->a.p) { return *u->a.p; }
int g(const union U *u) _requires(u->a._active && _live(*u->a.p)) { return get(&u->a); }
int take(union U *u) _requires(u->a._active) _ensures(return == _old(*u->a.p)) { int r = *u->a.p; *u->a.p = 0; return r; }

/* Must fail: with `b` live, nothing that `a.p` points at is owned. */
int stale(const union U *u) _requires(u->b._active) _ensures(return == *u->a.p) { return *u->a.p; }

/* Without a body, the contract alone asks for the ownership. */
void bump(union U *u) _requires(u->a._active) _ensures(u->a._active && *u->a.p == 7);
int use_bump(union U *u) _requires(u->a._active) _ensures(return == 7 && *u->a.p == 7)
{
    bump(u);
    return *u->a.p;
}

/* Taking an address reads nothing: a caller without the ownership still calls. */
int same(const union U *u, const int *r) _requires(u->a._active && &*u->a.p == r) { return &*u->a.p == r; }
int same_q(const struct Q *q, const int *r) _requires(q->u.a._active && &*q->u.a.p == r) { return same(&q->u, r); }
int same_w(const union U *u, const int *r) _requires(u->a._active && &u->a.s->w == r) { return &u->a.s->w == r; }
int same_w_q(const struct Q *q, const int *r) _requires(q->u.a._active && &q->u.a.s->w == r) { return same_w(&q->u, r); }
int same_i(const union U *u, const int *r) _requires(u->a._active && &u->a.s->arr[1] == r) { return &u->a.s->arr[1] == r; }
int same_i_q(const struct Q *q, const int *r) _requires(q->u.a._active && &q->u.a.s->arr[1] == r) { return same_i(&q->u, r); }
