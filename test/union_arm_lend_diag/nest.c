#include "pal.h"

/* A function with no contract takes the ownership of every tagged union in
   what it is handed, however deep: a copy of a struct holding the union, as
   a field of another struct or a member of another union, holds the same
   pointers. A caller that holds none of it is refused. */

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };
struct Q { int kind; union U u; };
struct R2 { int k; struct Q q; };
union W { struct Q q; long z; };

int peekv_r(struct R2 r);
int peek_r(const struct R2 *r);
int peekv_w(union W w);

int nest_v_bad(struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7 && *q->u.a.p == 7)
{
    struct R2 r;
    r.k = 0;
    r.q = *q;
    peekv_r(r);
    return *q->u.a.p;
}
int nest_p_bad(struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    struct R2 r;
    r.k = 0;
    r.q = *q;
    peek_r(&r);
    return *q->u.a.p;
}
int wrap_v_bad(struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    union W w;
    w.q = *q;
    peekv_w(w);
    return *q->u.a.p;
}
