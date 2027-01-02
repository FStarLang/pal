// A call through a function-pointer parameter the body has changed goes
// through its current value (#752): the one assigned, or the one a call given
// its address left there. Where a loop or the arms of an `if` leave the
// parameter alone, it keeps its value, and so the validity that value has.

#include "pal.h"
#include <stdint.h>

typedef void (*cb_t)(int32_t *x);
typedef void (*out_cb_t)(_out int32_t *x);

void zero(int32_t *x)
    _ensures(*x == 0)
{
    *x = 0;
}

void one(int32_t *x)
    _ensures(*x == 1)
{
    *x = 1;
}

void zero_out(_out int32_t *x)
    _ensures(*x == 0)
{
    *x = 0;
}

void one_out(_out int32_t *x)
    _ensures(*x == 1)
{
    *x = 1;
}

void set_one(cb_t *pp)
{
    *pp = one;
}

void keep(const cb_t *pp)
{
}

#define IS(fn)                                                                 \
    _refine((_slprop) _inline_pulse(                                           \
        is_valid $(this) true (pre_of Funcptr_##fn.func_##fn##__fp)            \
            (post_of Funcptr_##fn.func_##fn##__fp)))

struct holder {
    IS(zero) cb_t cb;
};

int32_t swap(cb_t f IS(zero), cb_t g IS(one))
    _ensures(return == 1)
{
    f = g;
    int32_t s = 5;
    f(&s);
    return s;
}

// A call given the address of `f` that leaves it alone.
int32_t kept(cb_t f IS(zero))
    _ensures(return == 0)
{
    keep(&f);
    int32_t s = 5;
    f(&s);
    return s;
}

// The value comes out of a struct field, whose own `_refine` says what it does.
int32_t from_field(struct holder *h, cb_t f IS(one))
    _ensures(return == 0)
{
    f = h->cb;
    int32_t s = 5;
    f(&s);
    return s;
}

void swap_out(out_cb_t f IS(zero_out), out_cb_t g IS(one_out), _out int32_t *r)
    _ensures(*r == 1)
{
    f = g;
    _ghost_stmt($witness (hide ()));
    f(r);
}

// Neither arm of the `if` writes `f`.
int32_t kept_if(cb_t f IS(zero), int32_t k)
    _ensures(return == 0)
{
    keep(&f);
    int32_t s = 5;
    if (k > 0)
        s = 6;
    f(&s);
    return s;
}

int32_t swap_if(cb_t f IS(zero), cb_t g IS(zero), int32_t k)
    _ensures(return == 0)
{
    f = g;
    int32_t s = 5;
    if (k > 0)
        s = 6;
    f(&s);
    return s;
}

// The same through an `if` annotated with a pure clause, and with one that
// states ownership.
int32_t kept_if_pure(cb_t f IS(zero), int32_t k)
    _ensures(return == 0)
{
    keep(&f);
    int32_t s = 5;
    if (k > 0)
        _ensures(s == 6)
    {
        s = 6;
    } else {
        s = 6;
    }
    f(&s);
    return s;
}

int32_t swap_if_own(cb_t f IS(zero), cb_t g IS(zero), int32_t k)
    _ensures(return == 0)
{
    f = g;
    int32_t s = 5;
    if (k > 0)
        _ensures(_inline_pulse(exists* v. int32_t_pts_to $&(s) 1.0R v))
    {
        s = 6;
    }
    f(&s);
    return s;
}

// Written, then an unrelated loop, then the call.
int32_t swap_then_loop(cb_t f IS(zero), cb_t g IS(zero))
    _ensures(return == 0)
{
    f = g;
    int32_t s = 5;
    for (int32_t i = 0; i < 2; i++)
        _invariant(0 <= i && i <= 2)
    {
        s = 6;
    }
    f(&s);
    return s;
}

// Called inside loops that do not write it.
int32_t swap_loop_call(cb_t f IS(zero), cb_t g IS(zero))
    _ensures(return == 0)
{
    f = g;
    int32_t s = 5;
    for (int32_t i = 0; i < 2; i++)
        _invariant(0 <= i && i <= 2 && (i == 0 || s == 0))
    {
        f(&s);
    }
    return s;
}

int32_t kept_while(cb_t f IS(zero))
    _ensures(return == 0)
{
    int32_t s = 5;
    keep(&f);
    int32_t i = 0;
    while (i < 2)
        _invariant(0 <= i && i <= 2 && (i == 0 || s == 0))
    {
        f(&s);
        i++;
    }
    return s;
}

int32_t kept_for(cb_t f IS(zero))
    _ensures(return == 0)
{
    int32_t s = 5;
    keep(&f);
    for (int32_t i = 0; i < 2; i++)
        _invariant(0 <= i && i <= 2 && (i == 0 || s == 0))
    {
        f(&s);
    }
    return s;
}

int32_t nested_loops(cb_t f IS(zero), cb_t g IS(zero))
    _ensures(return == 0)
{
    f = g;
    int32_t s = 5;
    f(&s);
    for (int32_t j = 0; j < 2; j++)
        _invariant(0 <= j && j <= 2 && s == 0)
    {
        for (int32_t i = 0; i < 2; i++)
            _invariant(0 <= i && i <= 2 && s == 0)
        {
            f(&s);
        }
    }
    return s;
}

// Written only after the loop that calls it.
int32_t write_after_loop(cb_t f IS(zero), cb_t g IS(zero))
    _ensures(return == 0)
{
    int32_t s = 5;
    for (int32_t i = 0; i < 2; i++)
        _invariant(0 <= i && i <= 2 && (i == 0 || s == 0))
    {
        f(&s);
    }
    f = g;
    return s;
}

int32_t use(void)
    _ensures(return == 2)
{
    int32_t r;
    swap_out(zero_out, one_out, &r);
    return swap(zero, one) + kept(zero) + r;
}

// Must fail: `f` holds `one` at the call.
int32_t swap_bad(cb_t f IS(zero), cb_t g IS(one))
    _ensures(return == 0)
{
    f = g;
    int32_t s = 5;
    f(&s);
    return s;
}

// Must fail: nothing says what `set_one` left in `f`.
int32_t set_one_bad(cb_t f IS(zero))
    _ensures(return == 0)
{
    set_one(&f);
    int32_t s = 5;
    f(&s);
    return s;
}

// Must fail: nor what `w` left there.
int32_t writer_bad(cb_t f IS(zero), void (*w)(cb_t *pp) IS(set_one))
    _ensures(return == 0)
{
    w(&f);
    int32_t s = 5;
    f(&s);
    return s;
}

// Must fail: the field's `_refine` says `zero`.
int32_t from_field_bad(struct holder *h, cb_t f IS(one))
    _ensures(return == 1)
{
    f = h->cb;
    int32_t s = 5;
    f(&s);
    return s;
}

// Must fail: `f` holds `one_out` at the call.
void swap_out_bad(out_cb_t f IS(zero_out), out_cb_t g IS(one_out), _out int32_t *r)
    _ensures(*r == 0)
{
    f = g;
    _ghost_stmt($witness (hide ()));
    f(r);
}

// Must fail, each: an arm of the `if`, or the loop, writes `f`, which may then
// hold `one`.
int32_t kept_if_bad(cb_t f IS(zero), cb_t g IS(one), int32_t k)
    _ensures(return == 0)
{
    keep(&f);
    int32_t s = 5;
    if (k > 0)
        f = g;
    f(&s);
    return s;
}

int32_t swap_if_bad(cb_t f IS(zero), cb_t g IS(zero), cb_t h IS(one), int32_t k)
    _ensures(return == 0)
{
    f = g;
    int32_t s = 5;
    if (k > 0)
        f = h;
    f(&s);
    return s;
}

int32_t swap_if_own_bad(cb_t f IS(zero), cb_t g IS(one), int32_t k)
    _ensures(return == 0)
{
    int32_t s = 5;
    if (k > 0)
        _ensures(_inline_pulse(exists* v. int32_t_pts_to $&(s) 1.0R v))
    {
        f = g;
    }
    f(&s);
    return s;
}

int32_t swap_then_loop_bad(cb_t f IS(zero), cb_t g IS(zero), cb_t h IS(one))
    _ensures(return == 0)
{
    f = g;
    int32_t s = 5;
    for (int32_t i = 0; i < 2; i++)
        _invariant(0 <= i && i <= 2)
    {
        f = h;
    }
    f(&s);
    return s;
}

int32_t swap_loop_call_bad(cb_t f IS(zero), cb_t g IS(zero), cb_t h IS(one))
    _ensures(return == 0)
{
    f = g;
    int32_t s = 5;
    for (int32_t i = 0; i < 2; i++)
        _invariant(0 <= i && i <= 2 && (i == 0 || s == 0))
    {
        f(&s);
        f = h;
    }
    return s;
}

int32_t kept_while_bad(cb_t f IS(zero), cb_t g IS(one))
    _ensures(return == 0)
{
    int32_t s = 5;
    keep(&f);
    int32_t i = 0;
    while (i < 2)
        _invariant(0 <= i && i <= 2 && (i == 0 || s == 0))
    {
        f(&s);
        f = g;
        i++;
    }
    return s;
}

int32_t nested_loops_bad(cb_t f IS(zero), cb_t g IS(one))
    _ensures(return == 0)
{
    int32_t s = 5;
    f(&s);
    for (int32_t j = 0; j < 2; j++)
        _invariant(0 <= j && j <= 2 && s == 0)
    {
        for (int32_t i = 0; i < 2; i++)
            _invariant(0 <= i && i <= 2 && s == 0)
        {
            f(&s);
            f = g;
        }
    }
    return s;
}

int32_t write_in_loop_bad(cb_t f IS(zero), cb_t g IS(one), int32_t n)
    _requires(n > 1 && n < 10)
    _ensures(return == 0)
{
    int32_t s = 5;
    for (int32_t i = 0; i < n; i++)
        _invariant(0 <= i && i <= n && (i == 0 || s == 0))
    {
        f(&s);
        f = g;
    }
    f = g;
    return s;
}

// Only so that `Funcptr_set_one` is emitted.
void take(void)
{
    void (*w)(cb_t *pp) = set_one;
}
