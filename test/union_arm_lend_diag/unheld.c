#include "pal.h"

/* A function with no contract takes a tagged union's ownership whole however
   it is handed the union, so a caller that does not hold that ownership is
   refused, unless it knows the live member to be one that owns nothing
   (`test/union_own_unchecked`). So is one holding it only to read. */

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };
struct Q { int kind; union U u; };

int peek_q(const struct Q *q);
int peek_u(const union U *u);
void wr_u(union U *u);
void wrn_q(_nullable struct Q *q);
int peekv_u(union U u);
int peekv_q(struct Q q);

union U gu;
struct Q gs;

int c_u(const union U *u) { return peek_u(u); }
int c_q(const struct Q *q) { return peek_q(q); }
int l_u(int *p) { union U u; u.a.p = p; u.a.x = 0; return peek_u(&u); }
int g_u(void) { return peek_u(&gu); }
int g_q(void) { return peek_q(&gs); }
int arr_q(const struct Q *qs _array) _requires(qs._length >= 2) { return peek_q(&qs[1]); }
/* A non-`const` parameter holds the ownership only where its contract names
   what the member owns, unlike a struct's (`mu.c`). */
void mn_q(struct Q *q) _requires(q->u.a._active) { wrn_q(q); }
int mid_q(const struct Q *r) { return peek_q(r); }
int lx_bad(void) _ensures(return == 7)
{
    int x = 7;
    union U u;
    u.a.p = &x;
    u.a.x = 0;
    wr_u(&u);
    return x;
}
int lv_bad(int *p) { union U u; u.a.p = p; u.a.x = 0; return peekv_u(u); }
int byval_qc_bad(const struct Q *q) _requires(q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    peekv_q(*q);
    return *q->u.a.p;
}
