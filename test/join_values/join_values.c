#include "pal.h"
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

struct in { int32_t x; int32_t y; };
struct out { struct in in; int32_t z; };
struct ctx { bool has; uint32_t v; };
struct req { struct ctx *c; uint32_t n; };
struct holder { int32_t *q; };
union _overlay slot { uint32_t w[2]; uint64_t raw; };

void set9(int32_t *q)
    _ensures(*q == 9)
{
    *q = 9;
}

void wr(void *d);

static void (*const PW)(void *d) = wr;
static void (*const P9)(int32_t *q) = set9;

/* #617: a pointee no arm writes keeps its value across an `if` join. */
int32_t if_pointee(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t if_reads_pointee(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = *p;
    }
    return r;
}

/* #617: a local no case writes keeps its value across a `switch` join, also
   when a case reads it, by name or through a pointer to it. */
int32_t switch_local(int32_t x)
    _ensures(return == 7)
{
    int32_t k = 7;
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return k;
}

int32_t switch_reads_local(int32_t x)
    _ensures(return == 7)
{
    int32_t k = 7;
    int32_t *pk = &k;
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = k; break;
    case 2: r = *pk; break;
    default: break;
    }
    return k;
}

/* #610: each condition reads what an earlier `if` may have written. Long
   enough that, without a name for each joined value, F* does not finish. */
int32_t chain(int32_t x)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (r == 0 && x == 1) { r = 1; }
    if (r == 0 && x == 2) { r = 2; }
    if (r == 0 && x == 3) { r = 3; }
    if (r == 0 && x == 4) { r = 4; }
    if (r == 0 && x == 5) { r = 5; }
    if (r == 0 && x == 6) { r = 6; }
    if (r == 0 && x == 7) { r = 7; }
    if (r == 0 && x == 8) { r = 8; }
    if (r == 0 && x == 9) { r = 9; }
    if (r == 0 && x == 10) { r = 10; }
    if (r == 0 && x == 11) { r = 11; }
    if (r == 0 && x == 12) { r = 12; }
    if (r == 0 && x == 13) { r = 13; }
    if (r == 0 && x == 14) { r = 14; }
    if (r == 0 && x == 15) { r = 15; }
    if (r == 0 && x == 16) { r = 16; }
    return r;
}

/* The same after an early `return`. */
int32_t guard_chain(int32_t x)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (x < 0) { return 0; }
    if (r == 0 && x == 1) { r = 1; }
    if (r == 0 && x == 2) { r = 2; }
    if (r == 0 && x == 3) { r = 3; }
    if (r == 0 && x == 4) { r = 4; }
    if (r == 0 && x == 5) { r = 5; }
    if (r == 0 && x == 6) { r = 6; }
    if (r == 0 && x == 7) { r = 7; }
    if (r == 0 && x == 8) { r = 8; }
    if (r == 0 && x == 9) { r = 9; }
    if (r == 0 && x == 10) { r = 10; }
    if (r == 0 && x == 11) { r = 11; }
    if (r == 0 && x == 12) { r = 12; }
    if (r == 0 && x == 13) { r = 13; }
    if (r == 0 && x == 14) { r = 14; }
    if (r == 0 && x == 15) { r = 15; }
    if (r == 0 && x == 16) { r = 16; }
    return r;
}

/* An `if` inside an arm is not given a name: the outer join would not
   relate it to the other arm's value. */
int32_t nested(int32_t x, int32_t y)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (y > 0) {
        if (x == 1) { r = 1; }
    }
    return r;
}

/* What an arm may change without naming it is not kept: an array or a
   pointee through a local pointer, a pointee with deep ownership, what
   `memset` fills, and anything an arm may reach through a pointer it
   declares. In a function that makes a call, every join binds every value
   afresh, as before. */
int32_t switch_array_pointer(int32_t x)
    _requires(x >= 0)
    _ensures(return == 0 || return == 5)
{
    int32_t arr[2] = {0, 0};
    _array int32_t *pa = arr;
    switch (x)
        _ensures(arr[1] == 0 || arr[1] == 5)
    {
    case 1: pa[1] = 5; break;
    default: break;
    }
    return arr[1];
}

int32_t switch_fill(int32_t x)
    _ensures(return >= 0)
{
    int32_t arr[2] = {0, 0};
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: memset(arr, 1, sizeof(arr)); r = 1; break;
    default: r = 2; break;
    }
    return r;
}

int32_t if_fill_union(union slot *u, int32_t x)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        memset(u, 0xAA, sizeof(*u));
        r = 1;
    }
    return r;
}

int32_t if_copy_call(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0 || *p == 9)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0 && (*p == 0 || *p == 9))
    {
        int32_t *q = p;
        set9(q);
        r = 1;
    }
    return r;
}

int32_t if_const_fp_owned(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0 || *p == 9)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0 && (*p == 0 || *p == 9))
    {
        P9(p);
        r = 1;
    }
    return r;
}

int32_t if_walk_in_arm(_array int32_t *a, int32_t x)
    _requires(a._length == 2 && a[1] == 0)
    _ensures(a[1] == 0 || a[1] == 5)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0 && (a[1] == 0 || a[1] == 5))
    {
        r = 1;
        if (x > 1) {
            int32_t *w = a + 1;
            *w = 5;
        }
    }
    return r;
}

int32_t if_walk(_array int32_t *a, int32_t x)
    _requires(a._length == 2 && a[1] == 0)
    _ensures(a[1] == 0 || a[1] == 5)
{
    int32_t *q = a + 1;
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0 && (a[1] == 0 || a[1] == 5))
    {
        *q = 5;
        r = 1;
    }
    return r;
}

int32_t if_memset(int32_t *p, int32_t x)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        memset(p, 0, sizeof(int32_t));
        r = 1;
    }
    return r;
}

uint32_t if_deep_own(struct req *r, bool f)
    _ensures(return <= 1)
{
    uint32_t x = 0;
    if (f)
        _ensures(x <= 1)
    {
        x = 1;
    }
    return x;
}

/* A pointee no case writes keeps its value across a `switch` join. */
int32_t switch_pointee(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = *p; break;
    default: r = 2; break;
    }
    return r;
}

/* A local whose address a local pointer holds can change through it: the
   `switch` join binds it afresh, and the `_ensures` says what it holds. */
int32_t switch_addressed(int32_t *p, int32_t x)
    _ensures(return == 5 || return == 7)
{
    int32_t k = 7;
    p = &k;
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0 && (k == 5 || k == 7))
    {
    case 1: *p = 5; break;
    default: r = 2; break;
    }
    return k;
}

/* The operand of `sizeof` is not evaluated, so `*p` is not written. */
int32_t sizeof_unevaluated(int32_t *p)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    size_t n = sizeof(&(int32_t){ *p = 1 });
    return (int32_t)(n - n);
}

/* Must fail: each function writes what it claims unchanged, directly,
   through a pointer that stands for it, or through `memcpy` or `wr`, which
   take their pointers without ownership and are assumed to write nothing:
   in an arm, through a function pointer, after a `goto`, or after the join. */
int32_t if_pointee_written_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        *p = 1;
        r = 1;
    }
    return r;
}

int32_t switch_pointee_written_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: *p = 1; break;
    default: r = 2; break;
    }
    return r;
}

int32_t if_alias_written_bad(struct out *o, int32_t x)
    _requires(o->in.x == 0)
    _ensures(o->in.x == 0)
{
    struct in *pi = &o->in;
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        pi->x = 1;
        r = 1;
    }
    return r;
}

int32_t switch_alias_written_bad(int32_t x)
    _ensures(return == 5)
{
    int32_t q = 5;
    int32_t nine = 9;
    int32_t *pq = &q;
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: memcpy(pq, &nine, sizeof(int32_t)); break;
    default: r = 2; break;
    }
    return q;
}

int32_t if_memcpy_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t one = 1;
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        int32_t *q = p;
        memcpy(q, &one, sizeof(int32_t));
        r = 1;
    }
    return r;
}

int32_t if_struct_memcpy_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t one = 1;
    struct holder h;
    h.q = p;
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        memcpy(h.q, &one, sizeof(int32_t));
        r = 1;
    }
    return r;
}

int32_t if_const_fp_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        PW(p);
        r = 1;
    }
    return r;
}

int32_t if_goto_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
        if (x == 1) { goto out; }
    }
    return r;
out:
    wr(p);
    return r;
}

int32_t if_then_external_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    wr(p);
    return r;
}

/* Must fail: `sizeof` does not evaluate its operand, so `*p` stays 0; and
   the model writes what C does not in a `_ghost_stmt`. */
int32_t if_sizeof_write_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 1)
{
    size_t n = sizeof(&(int32_t){ *p = 1 });
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r + (int32_t)(n - n);
}

int32_t if_ghost_write_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 1)
{
    _ghost_stmt(int32_t_write $(p) 1l);
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}
