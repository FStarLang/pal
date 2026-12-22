#include "pal.h"
#include <stddef.h>
#include <stdint.h>

/* Without an `_ensures`, one `if` per case: with hit and break flags this
   took over three minutes to verify (#609). */
int32_t many_cases(int32_t x)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (x) {
    case 1: r = 1; break;
    case 2: r = 2; break;
    case 3: r = 3; break;
    case 4: r = 4; break;
    case 5: r = 5; break;
    case 6: r = 6; break;
    case 7: r = 7; break;
    case 8: r = 8; break;
    default: r = 0; break;
    }
    return r;
}

/* `default` runs only when no case matches. Must fail. */
int32_t default_bad(int32_t x)
    _ensures(x == 2 ==> return == 0)
{
    int32_t r = 0;
    switch (x) {
    case 1: r = 1; break;
    case 2: r = 2; break;
    default: r = 0; break;
    }
    return r;
}

/* The `_ensures` need not hold before the switch when a case leaves by
   `goto` or `return` (#618). */
int32_t leave(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= -2)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: goto out;
    case 2: return -2;
    case 3: r = a; break;
    default: r = 0; break;
    }
out: _ensures(_live(r))
    return r;
}

/* The value a case returns is the function's. Must fail. */
int32_t leave_bad(int32_t v)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: return -1;
    default: r = 1; break;
    }
    return r;
}

/* Case 1 falls through into case 2, so `r` is `1 + a` for `v == 1`. Must
   fail. */
int32_t fall_through_bad(int32_t v, int32_t a)
    _requires(a >= 0 && a <= 100)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r <= 100)
    {
    case 1: r = 1;
    case 2: r = r + a; break;
    default: break;
    }
    return r;
}

/* The last case may return, and otherwise runs to the end of the switch,
   where the `_ensures` is false. Must fail. */
int32_t partial_bad(int32_t v, int32_t c)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    case 2: if (c) return 1; r = -2;
    }
    return r;
}

/* The same, with a true `_ensures`. */
int32_t partial_ok(int32_t v, int32_t c)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    case 2: if (c) return 1; r = 2;
    }
    return r;
}

/* Case 1 falls through into `default`, and no `break` ends the switch:
   the `_ensures` is false at its end. Must fail. */
int32_t into_default_bad(int32_t v)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1;
    default: r = -5;
    }
    return r;
}

/* After the switch, a case that returned did not run. */
int32_t ret_ok(int32_t kind, int32_t a)
    _requires(a >= 0)
    _ensures(kind == 1 ==> return == -1)
    _ensures(kind != 1 ==> return >= 0)
{
    int32_t r = 0;
    switch (kind)
        _ensures(_live(r) && r >= 0)
    {
    case 1: return -1;
    case 2: r = a; break;
    default: r = 0; break;
    }
    return r;
}

/* Every case returns, so nothing follows the switch. */
int32_t all_leave_ok(int32_t v)
    _ensures(return != 3)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: return 1;
    default: return 2;
    }
    return 3;
}

/* A local no case writes keeps its value. */
int32_t in_loop_ok(int32_t n)
    _requires(0 <= n && n <= 10)
    _ensures(return >= -1)
{
    int32_t r = 0;
    for (int32_t i = 0; i < n; i++)
        _invariant(_live(r) && 0 <= i && i <= n && r >= 0 && r <= i)
    {
        switch (i)
            _ensures(_live(r) && r >= 0 && r <= i + 1)
        {
        case 3: return -1;
        default: r = r + 1; break;
        }
    }
    return r;
}

/* `_old(d[i])` with a local `i`: the entry contents at the current `i`. */
void old_index_ok(_array int32_t *d)
    _requires(0 < d._length && d[0] < 100)
{
    size_t i = 0;
    d[i] = d[i] + 1;
    _assert(d[i] == _old(d[i]) + 1);
}

/* A quantifier variable named like a local is not that local. */
void old_bound_ok(_array int32_t *d)
{
    size_t k = 0;
    _assert(_forall(size_t k, _old(k < d._length) ==> d[k] == _old(d[k])));
}

/* A case that returns is not part of the join: `r` is initialised only by
   the cases that reach it. */
int32_t uninit_leave_ok(int32_t k)
    _ensures(return >= -1)
{
    int32_t r;
    switch (k)
        _ensures(_live(r) && r >= 0)
    {
    case 1: return -1;
    default: r = 0; break;
    }
    return r;
}

/* An error-path case writes the out-parameter and returns; the others write
   it at the join. */
int32_t out_leave_ok(int32_t k, _out int32_t *out)
    _ensures(*out >= -1 && return >= 0)
{
    int32_t r;
    switch (k)
        _ensures(_live(r) && r >= 0)
    {
    case 1: *out = -1; return 0;
    case 2: r = 2; break;
    default: r = 1; break;
    }
    *out = r;
    return r;
}

/* Must fail: the returning case does not run, but the others may set 0. */
int32_t uninit_leave_bad(int32_t k)
    _ensures(return != 0)
{
    int32_t r;
    switch (k)
        _ensures(_live(r) && r >= 0)
    {
    case 1: return -1;
    default: r = 0; break;
    }
    return r;
}
