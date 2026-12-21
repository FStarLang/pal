#include "pal.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* A label that several `goto`s reach and whose `_ensures` states more than
   `_live` is one join: the code after it is translated once (issue #611).
   The `_bad` and `_forgets` functions must fail (expected-verification-
   failures.txt); a `_forgets` one fails only if its label is a join. */

struct S { int32_t a; int32_t b; int32_t c; };

void use(struct S *s);

/* The issue's function, with a stated clause: slow with a copy per `goto`. */
int32_t cleanup(struct S *s, int32_t x)
    _ensures(s->c == return)
{
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
    if (x == 3) { err = 3; goto out; }
    if (x == 4) { err = 4; goto out; }
    if (x == 5) { err = 5; goto out; }
    if (x == 6) { err = 6; goto out; }
    if (x == 7) { err = 7; goto out; }
    if (x == 8) { err = 8; goto out; }
    if (x == 9) { err = 9; goto out; }
    if (x == 10) { err = 10; goto out; }
    if (x == 11) { err = 11; goto out; }
    if (x == 12) { err = 12; goto out; }
    if (x == 13) { err = 13; goto out; }
    if (x == 14) { err = 14; goto out; }
    if (x == 15) { err = 15; goto out; }
    if (x == 16) { err = 16; goto out; }
    s->a = x;
out: _ensures(err >= 0 && err <= 16)
    if (err != 0)
        s->b = err;
    if (s->a > 0)
        use(s);
    s->c = err;
    return err;
}

int32_t cleanup_forgets(struct S *s, int32_t x)
    _ensures(s->c == return && (return != 2 || x == 2))
{
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
    s->a = x;
out: _ensures(err >= 0 && err <= 2)
    if (s->a > 0)
        use(s);
    s->c = err;
    return err;
}

/* A `goto` out of a loop, an early `return`, and locals of the block. */
uint32_t find(uint32_t n, uint32_t stop)
    _ensures(return <= n)
{
    uint32_t i = 0;
    uint32_t result = 0;
    if (stop == 0) {
        uint32_t t = 0;
        result = t;
        goto out;
    }
    if (n == 1)
        return 1;
    uint32_t limit = n;
    while (i < limit)
        _invariant(i <= n && limit == n && result <= n)
    {
        if (i == stop) {
            result = i;
            goto out;
        }
        i = i + 1;
    }
    result = i;
out: _ensures(result <= n)
    return result;
}

/* `mid` is a join inside the block of the join `out`, and `low`, which one
   `goto` reaches, keeps its copies, which reach `out`. */
int32_t nested(int32_t x)
    _ensures(return > 0)
{
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = 2; goto mid; }
    if (x == 3) { err = 3; goto mid; }
    err = 4;
mid: _ensures(err >= 2 && err <= 4)
    if (x == 5) { err = 5; goto low; }
    err = err + 1;
low:
    if (x == 6) { err = 6; goto out; }
out: _ensures(err > 0)
    return err;
}

int32_t nested_forgets(int32_t x)
    _ensures(return > 0 && (return != 1 || x == 1))
{
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = 2; goto mid; }
    if (x == 3) { err = 3; goto mid; }
    err = 4;
mid: _ensures(err >= 2 && err <= 4)
    if (x == 5) { err = 5; goto low; }
    err = err + 1;
low:
    if (x == 6) { err = 6; goto out; }
out: _ensures(err > 0)
    return err;
}

/* Paths that disagree on what is initialised keep the copies. */
int32_t uneven(int32_t a)
    _ensures(return > 0)
{
    int32_t r;
    int32_t k = 0;
    if (a < 0) { r = 1; k = r; goto out; }
    if (a == 0) { k = 2; goto out; }
    k = 3;
out: _ensures(k > 0)
    return k;
}

/* A heap block still held at the label keeps the copies. */
int32_t heap_cleanup(int32_t x)
    _ensures(return >= 0)
{
    int32_t err = 0;
    int32_t *p = malloc(sizeof(int32_t));
    if (!p)
        return 0;
    *p = x;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
    err = 3;
out: _ensures(err > 0)
    free(p);
    return err;
}

/* An `_out` parameter written on every path before its `goto`. */
int32_t out_param(_out int32_t *o, int32_t x)
    _ensures(return >= 1 && return <= 3)
{
    int32_t r = 0;
    if (x == 1) { *o = 1; r = 1; goto out; }
    if (x == 2) { *o = 2; r = 2; goto out; }
    *o = 3;
    r = 3;
out: _ensures(r >= 1 && r <= 3)
    return r;
}

int32_t gflag;

void set_gflag(void)
    _ensures(gflag == 1)
{
    gflag = 1;
}

static void (*const P_SET)(void) = set_gflag;

/* A call through a function pointer may change a global. */
int32_t indirect_call(int32_t x)
    _requires(gflag == 0)
    _ensures(return >= 1 && return <= 3)
{
    void (*f)(void) = P_SET;
    int32_t err = 0;
    if (x == 1) { f(); err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
    err = 3;
out: _ensures(err >= 1 && err <= 3)
    return err;
}

/* What no path touches keeps its value: a pointee and a global. */
int32_t keep_pointee(int32_t *p, int32_t x)
    _requires(*p == 0 && gflag == 0)
    _ensures(*p == 0 && gflag == 0 && return >= 0)
{
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
out: _ensures(err >= 0 && err <= 2)
    return err;
}

void setp(int32_t *q)
    _ensures(*q == 9)
{
    *q = 9;
}

/* A local changed through a pointer that stands for it. */
int32_t alias_call(int32_t x)
    _ensures(return == 5 || return == 9)
{
    int32_t q = 5;
    int32_t *pq = &q;
    int32_t err = 0;
    if (x == 1) { setp(pq); err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
out: _ensures(err >= 0 && (q == 5 || q == 9))
    return q;
}

int32_t ga[4];

/* A global array no path writes, named in the clause. */
int32_t global_array(int32_t x)
    _ensures(return == 5)
{
    ga[0] = 5;
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
    err = 3;
out: _ensures(err >= 1 && ga[0] == 5)
    return ga[0];
}

void fill(_array int32_t *a)
    _requires(a._length == 2)
    _ensures(a[1] == 5)
{
    a[1] = 5;
}

/* A path that hands an array to a call keeps the copies. */
int32_t array_call(int32_t x)
    _ensures(return == 0 || return == 5)
{
    int32_t arr[2] = {0, 0};
    int32_t err = 0;
    if (x == 1) { fill(arr); err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
    err = 3;
out: _ensures(err >= 1 && (arr[1] == 0 || arr[1] == 5))
    return arr[1];
}

/* What a path leaves in a local array or union is not what the others do. */
int32_t array_value(int32_t x)
    _ensures(return == 5)
{
    int32_t arr[2] = {0, 0};
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { arr[1] = 5; err = 2; goto out; }
    err = 3;
out: _ensures(err > 0)
    fill(arr);
    return arr[1];
}

union U { int32_t i; uint32_t u; };

int32_t union_member(int32_t x)
    _ensures(return == 5 || return == 6)
{
    union U v;
    int32_t err = 0;
    v.i = 5;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { v.i = 6; err = 2; goto out; }
    err = 3;
out: _ensures(err > 0 && (v.i == 5 || v.i == 6))
    return v.i;
}

int32_t union_copy(int32_t x)
    _ensures(return == 5 || return == 6)
{
    union U a;
    union U b;
    a.i = 5;
    b.i = 6;
    union U v = a;
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { v = b; err = 2; goto out; }
    err = 3;
out: _ensures(err > 0 && (v.i == 5 || v.i == 6))
    union U w = v;
    return w.i;
}

/* The clause is checked at each `goto`: a = 2 breaks it. */
int32_t clause_bad(int32_t a)
    _ensures(return == 1)
{
    int32_t err = 0;
    if (a == 1) { err = 1; goto out; }
    if (a == 2) { err = -2; goto out; }
    err = 3;
out: _ensures(err >= 0)
    return 1;
}

static const int32_t x = 0;

/* At the label `x` is the local, -5 on two paths, not the global. */
int32_t scope_bad(int32_t a)
    _ensures(return > 0)
{
    int32_t r = 0;
    if (a == 0) { r = 1; goto out; }
    int32_t x = -5;
    if (a == 1) { r = x + 7; goto out; }
    r = 3;
out: _ensures(r > 0 && x == 0)
    return r;
}

/* The `return x` after the label reads the local, 5 on the last path. */
int32_t scope_code_bad(int32_t a)
    _ensures(return == 0)
{
    int32_t r = 0;
    if (a == 1) { r = 1; goto out; }
    if (a == 2) { r = 2; goto out; }
    int32_t x = 5;
    r = x;
out: _ensures(r > 0)
    return x;
}

/* The code after `out`, reached from the joined `mid`, reads the local x:
   5 for a = 5. */
int32_t nested_scope_bad(int32_t a)
    _ensures(return == 0)
{
    int32_t r = 0;
    if (a == 1) { r = 1; goto out; }
    if (a == 2) { r = 2; goto mid; }
    if (a == 3) { r = 3; goto mid; }
    int32_t x = 5;
    r = x;
mid: _ensures(r > 0)
    if (a == 7) { r = 7; goto out; }
    r = 4;
out: _ensures(r > 0)
    return x;
}

/* The same, with the local declared in the block of the copied `mid`. */
int32_t nested_decl_bad(int32_t a)
    _ensures(return == 0)
{
    int32_t r = 0;
    if (a == 1) { r = 1; goto out; }
    if (a == 2) { r = 2; goto mid; }
    int32_t x = 5;
    r = x;
mid:
    if (a == 7) { r = 7; goto out; }
    r = 4;
out: _ensures(r > 0)
    return x;
}

/* A mutable `_nullable` parameter, opened or not, is not in the frame:
   copies. */
int32_t nullable_param(_nullable int32_t *p, int32_t x)
    _ensures(return > 0)
{
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
    err = 3;
out: _ensures(err > 0)
    return err;
}

int32_t nullable_opened(_nullable int32_t *p, int32_t x)
    _ensures(return >= 0)
{
    if (!p)
        return 0;
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { *p = 2; err = 2; goto out; }
    err = 3;
out: _ensures(err > 0)
    *p = err;
    return err;
}

_ensures(0)
void stop(void);

/* A `goto` out of a loop inside one with a ghost `break` flag: copies. */
uint32_t loop_stop(uint32_t n)
    _requires(n < 100)
    _ensures(return <= n)
{
    uint32_t i = 0;
    uint32_t r = 0;
    while (i < n)
        _invariant(_live(i) && _live(r) && i <= n)
        _requires(i != 7)
        _ensures(i == 7)
    {
        uint32_t k = 0;
        while (k < 3)
            _invariant(_live(k) && _live(r) && k <= 3 && i < n)
        {
            if (k == 1) { r = 1; goto fail; }
            if (k == 2) { r = 2; goto fail; }
            k++;
        }
        i++;
        if (i == 7)
            break;
    }
    return i;
fail: _ensures(r > 0)
    stop();
    return 0;
}

/* A path that clears a local array. */
uint8_t memset_local(int32_t a)
    _ensures(return == 0 || return == 1)
{
    uint8_t buf[4] = {1, 1, 1, 1};
    int32_t r = 0;
    if (a == 1) { memset(buf, 0, sizeof(buf)); r = 1; goto out; }
    if (a == 2) { r = 2; goto out; }
    r = 3;
out: _ensures(r > 0 && (buf[0] == 0 || buf[0] == 1))
    return buf[0];
}

int32_t inc(int32_t a)
    _requires(a < 100)
    _ensures(return == a + 1)
{
    return a + 1;
}

int32_t dec(int32_t a)
    _requires(a > -100)
    _ensures(return == a - 1)
{
    return a - 1;
}

/* A struct held in pieces at the gotos, or ownership the label's clause
   states in Pulse: copies. */
struct In { int32_t a; int32_t b; };
struct Out { int32_t t; struct In in; };

int32_t pieces(struct Out *o, int32_t x)
    _ensures(return > 0)
{
    int32_t err = 0;
    _ghost_stmt(Struct_Out.struct_Out_focus_in $(o));
    _assert(_inline_pulse(Struct_Out.struct_Out_hole_in $(o) 1.0R _));
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
    err = 3;
out: _ensures(err > 0)
    o->in.a = 9;
    _ghost_stmt(Struct_Out.struct_Out_unfocus_in $(o));
    return err;
}

int32_t exists_clause(int32_t *p, int32_t x)
    _ensures(return > 0)
{
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { *p = 3; err = 2; goto out; }
    err = 3;
out: _ensures(err > 0 && (_slprop)_inline_pulse(exists* v. int32_t_pts_to $(p) 1.0R v))
    *p = 4;
    return err;
}

int32_t wildcard_clause(int32_t *p, int32_t x)
    _ensures(return > 0)
{
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { *p = 3; err = 2; goto out; }
    err = 3;
out: _ensures(err > 0 && (_slprop)_inline_pulse(int32_t_pts_to $(p) 1.0R _))
    *p = 4;
    return err;
}

/* Nor is what the contract grants by hand, or a validity a store seeds:
   copies. */
int32_t loan(_plain int32_t *q, int32_t x)
    _ghost_arg(int32_t value)
    _preserves(_inline_pulse(int32_t_pts_to $(q) 1.0R $(value)))
    _ensures(return == value)
{
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
    err = 3;
out: _ensures(err > 0)
    return *q;
}

int32_t callback(int32_t (*op)(int32_t)
                     _refine((_slprop) _inline_pulse(
                         is_valid $(this) true
                             (pre_of Funcptr_inc.func_inc__fp)
                             (post_of Funcptr_inc.func_inc__fp))),
                 int32_t a)
    _requires(a > -50 && a < 50)
    _ensures(return == a + 1)
{
    int32_t err = 0;
    if (a == 1) { err = 1; goto out; }
    if (a == 2) { err = 2; goto out; }
    err = 3;
out: _ensures(err > 0)
    return op(a);
}

int32_t seeded_fp(int32_t x)
    _requires(x > -50 && x < 50)
    _ensures(return == x + 1)
{
    int32_t (*fp)(int32_t) = inc;
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = 2; goto out; }
    err = 3;
out: _ensures(err > 0)
    return fp(x);
}

static int32_t (*const P_INC)(int32_t) = inc;
static int32_t (*const P_DEC)(int32_t) = dec;

/* On the path x == 2, which reaches `out` through the copied label `mid`,
   `fp` holds `dec`. The validity of `fp` is seeded, so `out` is copied too;
   `mid_arr_bad` and `mid_union_bad` are the same shape with a join. */
int32_t lost_bad(int32_t x)
    _requires(x > -50 && x < 50)
    _ensures(return == x + 1)
{
    int32_t (*fp)(int32_t) = P_INC;
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { fp = P_DEC; err = 2; goto mid; }
    err = 3;
mid:
    if (x == 5) { err = 5; goto out; }
out: _ensures(err >= 0)
    return fp(x);
}

/* A path through the copied label `mid` reaches the joined `out` and is
   checked against its clause there. */
int32_t mid_arr(int32_t x)
    _requires(x > -50 && x < 50)
    _ensures(return == 0)
{
    int32_t a[2] = {0, 0};
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { a[0] = 0; err = 2; goto mid; }
    err = 3;
mid:
    if (x == 5) { err = 5; goto out; }
out: _ensures(err >= 0 && a[0] == 0)
    return a[0];
}

/* On the path x == 2, through `mid`, a[0] is 1 at the `goto out`. */
int32_t mid_arr_bad(int32_t x)
    _requires(x > -50 && x < 50)
    _ensures(return == 0)
{
    int32_t a[2] = {0, 0};
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { a[0] = 7; err = 2; goto mid; }
    err = 3;
mid:
    if (x == 5) { err = 5; goto out; }
out: _ensures(err >= 0 && a[0] == 0)
    return a[0];
}

/* On the path x == 2, through `mid`, `u` is the active member of `v`, so
   which member is active is not known after `out`. */
int32_t mid_union_bad(int32_t x)
    _requires(x > -50 && x < 50)
{
    union U v;
    v.i = 0;
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { v.u = 1; err = 2; goto mid; }
    err = 3;
mid:
    if (x == 5) { err = 5; goto out; }
out: _ensures(err >= 0)
    return v.i;
}

struct N { int32_t n; };

/* A field named like a local of the scope a `goto` leaves is not that
   local: `s->n` in the clause is no reason to copy or to reject. */
int32_t field_named(struct N *s, int32_t a)
    _requires(s->n == 0)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (a == 1) { int32_t n = 7; r = n; goto out; }
out: _ensures(s->n == 0 && r >= 0)
    return r;
}

int32_t field_named_join(struct N *s, int32_t a)
    _requires(s->n == 0)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (a == 1) { int32_t n = 7; r = n; goto out; }
    if (a == 2) { int32_t n = 8; r = n; goto out; }
out: _ensures(s->n == 0 && r >= 0)
    return r;
}
