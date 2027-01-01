#include "union_field_arm_own.h"

/* #625: a tagged union that is a field of a struct. Its live member owns what
   its pointers reach for a function whose contract names such a target. */

typedef struct Q Q_t;

static int get(const struct A *a) _ensures(return == *a->p) { return *a->p; }
void set3(struct A *a) _ensures(*a->p == 3) { *a->p = 3; }

#define ARM(q) (&(q)->u.a)

int fq(const struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(return == *q->u.a.p)
{
    return *q->u.a.p;
}

int gq(const Q_t *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(return == *q->u.a.p)
{
    return get(ARM(q));
}

/* Parentheses, `?:` and `switch` around the same reads. */
int pick(const struct Q *q, int k) _requires(q->u.a._active && _live(*q->u.a.p))
{
    switch (k) {
    case 0:
        return q->kind ? 0 : *(*q).u.a.p;
    default:
        return get(&(*q).u.a);
    }
}

/* A loop reading through the pointer each time. */
int sum(const struct Q *q, int n) _requires(q->u.a._active && _live(*q->u.a.p) && n >= 0 && n <= 4 && *q->u.a.p >= 0 && *q->u.a.p <= 100)
{
    int s = 0;
    for (int i = 0; i < n; i++)
        _invariant(i >= 0 && i <= n && s >= 0 && s <= i * 100 && *q->u.a.p <= 100)
    {
        s += *q->u.a.p;
    }
    return s;
}

/* A write through the owned pointer, and a write to a field it does not own. */
int take(struct Q *q) _requires(q->u.a._active) _ensures(q->u.a._active && return == _old(*q->u.a.p) && *q->u.a.p == 0)
{
    int r = *q->u.a.p;
    *q->u.a.p = 0;
    q->u.a.x = 5;
    return r;
}

/* A store to another field of the struct, and a loop that reads and writes. */
int relabel(struct Q *q, int n) _requires(q->u.a._active && _live(*q->u.a.p) && n >= 0 && n <= 4 && *q->u.a.p == 1) _ensures(q->u.a._active && return == n && *q->u.a.p == 1)
{
    int s = 0;
    q->kind = 1;
    for (int i = 0; i < n; i++)
        _invariant(i >= 0 && i <= n && s == i && q->u.a._active && *q->u.a.p == 1)
    {
        q->u.a.x = i;
        s += *q->u.a.p;
    }
    return s;
}

/* The join of a `switch` whose arms read and lend. */
int sw(struct Q *q, int k) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(q->u.a._active && return == *q->u.a.p)
{
    int r = 0;
    switch (k) {
    case 0:
        r = *q->u.a.p;
        break;
    default:
        r = get(&q->u.a);
        break;
    }
    return r;
}

/* No ownership is asked for: a member that owns nothing, and storage to fill. */
long getz(const struct B *b) _ensures(return == b->z) { return b->z; }
long zq(const struct Q *q) _requires(q->u.b._active) _ensures(return == q->u.b.z) { return getz(&q->u.b); }
void mk(_out struct A *a, int *p) _ensures(a->p == p) { a->p = p; a->x = 0; }
void reset(struct Q *q, int *p) _ensures(q->u.a._active && q->u.a.p == p) { mk(&q->u.a, p); }

/* A call keeps the ownership when the callee is checked against a contract,
   or has none but could only write through a pointer to `const` what the
   member owns. */
int peek_checked(const struct Q *q) _requires(q->kind >= 0);
int via_checked(const struct Q *q) _requires(q->kind >= 0 && q->u.a._active && *q->u.a.p == 7) _ensures(return == 7)
{
    peek_checked(q);
    return *q->u.a.p;
}
struct AC { const int *p; int x; };
union UC { struct AC c; struct B b; };
struct QC { int kind; union UC u; };
int peek_qc(const struct QC *q);
int via_qc(const struct QC *q) _requires(q->u.c._active && *q->u.c.p == 7) _ensures(return == 7)
{
    peek_qc(q);
    return *q->u.c.p;
}

/* A callee that writes through the member it is lent. */
void setq(struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(q->u.a._active && *q->u.a.p == 3)
{
    set3(&q->u.a);
}

/* A callee that may write the struct, and carries the ownership too. */
void setq2(struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(q->u.a._active && *q->u.a.p == 3)
{
    setq(q);
}

/* The ownership is the caller's to pass on. */
int callq(const struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(return == *q->u.a.p)
{
    int a = fq(q);
    int b = gq(q);
    return a == b ? a : 0;
}

/* A struct with two such unions, and one that also owns a pointer itself. */
struct Q2 { union U u; union U w; };
int both(const struct Q2 *q) _requires(q->u.a._active && q->w.a._active && _live(*q->u.a.p) && _live(*q->w.a.p) && *q->u.a.p == 1 && *q->w.a.p == 2) _ensures(return == 3)
{
    return *q->u.a.p + get(&q->w.a);
}

struct Q3 { int *r; union U u; };
int mixed(const struct Q3 *q) _requires(q->u.a._active && _live(*q->u.a.p) && *q->r == 1 && *q->u.a.p == 2) _ensures(return == 3)
{
    return *q->r + *q->u.a.p;
}

/* Must fail: each claims something false. */
int fq_bad(const struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(return == *q->u.a.p + 1)
{
    return *q->u.a.p;
}

int gq_bad(const struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(return == 0)
{
    return get(&q->u.a);
}

int stale(const struct Q *q) _requires(q->u.b._active) _ensures(return == *q->u.a.p) { return *q->u.a.p; }

void setq_bad(struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p)) _ensures(q->u.a._active && *q->u.a.p == 4)
{
    set3(&q->u.a);
}

int mixed_bad(const struct Q3 *q) _requires(q->u.a._active && _live(*q->u.a.p) && *q->r == 1 && *q->u.a.p == 2) _ensures(return == 4)
{
    return *q->r + *q->u.a.p;
}

int via_qc_bad(const struct QC *q) _requires(q->u.c._active && *q->u.c.p == 7) _ensures(return == 8)
{
    peek_qc(q);
    return *q->u.c.p;
}
