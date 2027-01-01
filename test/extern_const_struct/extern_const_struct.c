/* #608: with no body and no contract, a `const` pointer parameter keeps only
 * what C's `const` protects: `*s`, but not what a pointer to non-`const` in it
 * reaches, which a valid C body may write. */

#include "pal.h"

struct S { int *p; int n; };
typedef struct S *SP;
struct In { int *q; };
struct Out { struct In in; int k; };
struct CS { const int *p; int n; };
struct V { int x; };
struct CV { const struct V *v; };
struct TM { int year; const char *zone; };
struct _refine(*this.p >= 0) R { int *p; int n; };
struct PP { int *const *pp; };
struct node { struct node *const *pp; int v; };
struct NF { _nullable int *maybe; const int *p; };
struct AF { _array int *a; int n; };
struct EF { struct AF in; int k; };
struct H { long opaque; };
union _overlay UF { _owning struct AF af; struct H h; };
struct M { const int *c; int *w; const int *const *cc; };
struct MR { const int **pc; int *w; };
struct Early { int *p; };
struct Later { int *p; };
struct L;
struct Late;
struct ops {
    const char *name;
    int (*fn)(int);
    const void *priv;
    _core_ref int *back;
    struct ops *next;
    struct In ins[2];
    union { int *p; long l; } u;
};

void touch(const struct S *s);
void maybe_touch(_nullable const struct S *s);
void touch_sp(const SP s);
void look(const struct S *s) _requires(s->n >= 0);
void look_out(const struct Out *o);
void look_cs(const struct CS *s);
void look_cv(const struct CV *o);
char *fmt_tm(const struct TM *t);
void touch_r(const struct R *r);
void maybe_touch_r(_nullable const struct R *r);
void touch_pp(const struct PP *s);
void touch_node(const struct node *n);
void look_nf(const struct NF *s);
void touch_af(const struct AF *s);
void maybe_touch_af(_nullable const struct AF *s);
void touch_ef(const struct EF *e);
void touch_uf(const union UF *u);
void touch_early(const struct Early *s);
void touch_later(const struct Later *s);
void touch_l(const struct L *l);
struct L { int *p; };
void late(const struct Late *s);
struct Late { const int *p; int n; };
void use_ops(const struct ops *o);
void look_m(const struct M *m);
void look_mr(const struct MR *m);
/* Not checked, and writes what C's `const` does not protect. */
_pal_admit void touch_admit(const struct S *s) { *s->p = 0; }

/* Must fail: the issue's reproducer. */
int f(struct S *s)
    _requires(*s->p == 1)
    _ensures(return == 1)
{
    touch(s);
    return *s->p;
}

/* Must fail: the same behind `_nullable`. */
int f_nullable(struct S *s)
    _requires(*s->p == 1)
    _ensures(return == 1)
{
    maybe_touch(s);
    return *s->p;
}

/* Must fail: `const SP` is `struct S *const`, so even `s->n` may change. */
int f_typedef(struct S *s)
    _requires(s->n == 1)
    _ensures(return == 1)
{
    touch_sp(s);
    return s->n;
}

/* Must fail: `o->in.q` is in `*o`, but `*o->in.q` is not. */
int f_embedded(struct Out *o)
    _requires(*o->in.q == 1)
    _ensures(return == 1)
{
    look_out(o);
    return *o->in.q;
}

/* Must fail: `*s->pp` is `const`, but `**s->pp` is not. */
void f_chain(struct PP *s)
{
    int a = **s->pp;
    touch_pp(s);
    int b = **s->pp;
    _assert(a == b);
}

/* Must fail: the body of an `_pal_admit` function is not checked either. */
int f_admit(struct S *s)
    _requires(*s->p == 1)
    _ensures(return == 1)
{
    touch_admit(s);
    return *s->p;
}

/* Must fail: `*m->w` may be written, even though `*m->c` may not. */
int f_mixed(struct M *m)
    _requires(*m->w == 1)
    _ensures(return == 1)
{
    look_m(m);
    return *m->w;
}

/* Must fail: `**m->pc` is `const`, but `*m->pc` may be pointed elsewhere. */
void f_redirect(struct MR *m)
{
    int a = **m->pc;
    look_mr(m);
    int b = **m->pc;
    _assert(a == b);
}

/* Must fail: `**n->pp` is a `struct node`, in `_own`, and not `const`. */
void f_self(struct node *n)
{
    int a = (*n->pp)->v;
    touch_node(n);
    int b = (*n->pp)->v;
    _assert(a == b);
}

/* Must fail, whichever file's declaration is kept: `a_opaque.c` and
 * `z_opaque.c` declare these functions with the struct left incomplete. */
int f_opaque_first(struct Early *s)
    _requires(*s->p == 1)
    _ensures(return == 1)
{
    touch_early(s);
    return *s->p;
}

int f_opaque_last(struct Later *s)
    _requires(*s->p == 1)
    _ensures(return == 1)
{
    touch_later(s);
    return *s->p;
}

/* Must fail: `struct L` was incomplete where `touch_l` was declared. */
int f_incomplete(struct L *l)
    _requires(*l->p == 1)
    _ensures(return == 1)
{
    touch_l(l);
    return *l->p;
}

/* The struct itself is unchanged, assuming the callee does not cast `const`
 * away to write it (C allows that, as `*s` is not defined `const`). Reading
 * `*s->p` afterwards relies on what is also still assumed of such a function:
 * it hands back, unfreed and not resized (e.g. by `realloc`), what `_own`
 * holds. */
int keeps_struct(struct S *s)
    _requires(s->n == 3)
    _ensures(return == 3)
{
    touch(s);
    maybe_touch(s);
    int x = *s->p;
    return s->n;
}

/* A written contract keeps the deep reading of `const`. */
int with_contract(struct S *s)
    _requires(s->n == 0 && *s->p == 1)
    _ensures(return == 1)
{
    look(s);
    return *s->p;
}

/* What only pointers to `const` reach is kept. */
int cf(struct CS *s)
    _requires(*s->p == 1)
    _ensures(return == 1)
{
    look_cs(s);
    return *s->p;
}

int cf2(struct CV *o)
    _requires(o->v->x == 1)
    _ensures(return == 1)
{
    look_cv(o);
    return o->v->x;
}

/* ... also next to what may be written. */
int mixed(struct M *m)
    _requires(*m->c == 1)
    _ensures(return == 1)
{
    int a = **m->cc;
    look_m(m);
    int b = **m->cc;
    _assert(a == b);
    return *m->c;
}

/* `const SP` asks for `*s` as a `struct S *` would, and gives it back. */
int typedef_ok(struct S *s)
    _ensures(return == 4)
{
    touch_sp(s);
    s->n = 4;
    *s->p = 5;
    return s->n;
}

/* A borrower can still pass it on, as with `asctime(const struct tm *)`. */
int show(const struct TM *t)
    _requires(t->year == 120)
    _ensures(return == 120)
{
    fmt_tm(t);
    return t->year;
}

/* What `_own` does not hold does not count: an ops table borrowed or owned. */
int ops_borrowed(const struct ops *o)
    _ensures(return == 0)
{
    use_ops(o);
    return 0;
}

int ops_owned(struct ops *o)
    _requires(*o->name == 97)
    _ensures(return == 97)
{
    use_ops(o);
    return *o->name;
}

/* A `_nullable` field is not in `_own`. */
int nullable_field(const struct NF *s)
    _ensures(return == 0)
{
    look_nf(s);
    return 0;
}

/* `s->a` is unchanged, and so is the length of the extent it points to, also
 * behind `_nullable`, in an embedded struct and in an `_owning` member. */
void array_len(struct AF *s)
    _requires(s->a._length == 1)
{
    touch_af(s);
    s->a[0] = 5;
}

void array_len_nullable(struct AF *s)
    _requires(s->a._length == 1)
{
    maybe_touch_af(s);
    s->a[0] = 5;
}

void array_len_embedded(struct EF *e)
    _requires(e->in.a._length == 1)
{
    touch_ef(e);
    e->in.a[0] = 5;
}

void array_len_owning(union UF *u)
    _requires(u->af.a._length == 1)
{
    touch_uf(u);
    u->af.a[0] = 5;
}

/* A struct completed after the declaration is judged by its definition. */
int late_const(struct Late *s)
    _requires(*s->p == 1)
    _ensures(return == 1)
{
    late(s);
    return *s->p;
}

/* The type's refinement still holds of what comes back (`maybe_touch_r`'s
 * contract states it as well). */
int refined(struct R *r)
    _ensures(return >= 0)
{
    touch_r(r);
    return *r->p;
}
