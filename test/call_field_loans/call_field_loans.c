// A call that lends a field reads a pointer field passed beside it first
// (#626), and lends fields at different depths of one struct, or reached by
// reading one pointer, from a single opening of it (#627).
#include "pal.h"

struct S { _core_ref int *p; int a; };
struct In { int x; int y; int z; int w; };
struct N { int a; struct In in; };
struct T { struct In *q; struct In *r; };
struct U { int a; struct In *q; };
struct A { int x; int y; struct In w; };
struct B { int z; struct In w; };
union UU { struct A a; struct B b; };

void set(int *dst, _plain int *src) { *dst = 1; }
void set_rev(_plain int *src, int *dst) { *dst = 1; }
void set2(int *p, int *r) _ensures(*p == 1 && *r == 2) { *p = 1; *r = 2; }
void out_set(_out int *p, int *r) _ensures(*p == 1 && *r == 2) { *p = 1; *r = 2; }
void set4(int *a, int *b, int *c, int *d)
  _ensures(*a == 1 && *b == 2 && *c == 3 && *d == 4) { *a = 1; *b = 2; *c = 3; *d = 4; }

void ptr_field(struct S *s) { set(&s->a, s->p); }
void ptr_field_rev(struct S *s) { set_rev(s->p, &s->a); }

void nested(struct N *s) { set2(&s->a, &s->in.y); }
void nested_rev(struct N *s) { set2(&s->in.y, &s->a); }
void same_read(struct T *t) { set2(&t->q->x, &t->q->y); }
// A single loan through a pointer read is still opened before `a` is focused.
void read_first(struct U *u) { set2(&u->a, &u->q->x); }

// C leaves the order of arguments open, so `bump` has a statement of its own.
struct SC { int *_plain p; int a; };
int bump(struct SC *s, int *_plain n) _ensures(s->p == n && s->a == _old(s->a)) { s->p = n; return 0; }
void stash(struct SC *d, int *_plain v, int k) _ensures(d->p == v && d->a == _old(d->a)) { d->p = v; }
void no_lend_order(struct SC *s, struct SC *d, int *_plain n) _ensures(d->p == n) { int k = bump(s, n); stash(d, s->p, k); }

// A struct still being filled keeps lending the nested field on its own.
int fill_local(void)
  _ensures(return == 3)
{
  struct N n;
  n.in = (struct In){ 0, 0, 0, 0 };
  out_set(&n.a, &n.in.y);
  return n.a + n.in.y;
}

// Expected to fail: the loans are of different objects, or of the same
// bytes at another type, so they must not be lent together.
void nested_bad(struct N *s, struct N *u)
  _requires(s->in.y == 0)
  _ensures(s->in.y == 2)
{
  set2(&s->a, &u->in.y);
}

void arms_bad(union UU *u)
  _requires(u->a._active && u->a.w.y == 0)
  _ensures(u->a._active && u->a.w.y == 2)
{
  set2(&u->a.x, &u->b.w.y);
}

void cast_bad(struct A *p)
  _requires(p->w.y == 0)
  _ensures(p->w.y == 2)
{
  set2(&p->x, &((struct B *)p)->w.y);
}

void four_bad(struct T *t)
  _requires(t->q->z == 0)
  _ensures(t->q->z == 3)
{
  set4(&t->q->x, &t->q->y, &t->r->z, &t->r->w);
}
