// `_nullable _out` parameters through function pointers (#638): the argument
// goes to the callee behind its null guard, as in a direct call.

#include "pal.h"
#include <stddef.h>
#include <stdint.h>

void maybe_zero(_nullable _out int32_t *p)
{
    if (p != NULL) {
        *p = 0;
    }
}

static void maybe_one(_nullable _out int32_t *p)
{
    if (p != NULL) {
        *p = 1;
    }
}

void init_out(_out int32_t *status)
    _ensures(*status == 0)
{
    *status = 0;
}

struct pair {
    int32_t a;
    int32_t b;
};

struct _refine(this.lo <= this.hi) range {
    int32_t lo;
    int32_t hi;
};

void maybe_range(_nullable _out struct range *p)
{
    if (p != NULL) {
        p->lo = 0;
        p->hi = 1;
    }
}

struct nops {
    void (*init)(_nullable _out int32_t *p);
};

const struct nops table = { .init = maybe_zero };

void known_null(void)
{
    void (*f)(_nullable _out int32_t *p) = maybe_zero;
    f(NULL);
}

int32_t known_local(void)
{
    void (*f)(_nullable _out int32_t *p) = maybe_zero;
    int32_t s;
    f(&s);
    return s;
}

int32_t known_written_local(void)
{
    void (*f)(_nullable _out int32_t *p) = maybe_one;
    int32_t s = 4;
    f(&s);
    f(0);
    return s;
}

int32_t known_field(void)
    _ensures(return == 1)
{
    void (*f)(_nullable _out int32_t *p) = maybe_zero;
    struct pair q = { 1, 2 };
    f(&q.b);
    return q.a;
}

// What comes back is a `struct range`, so its refinement holds.
int32_t known_struct(void)
    _ensures(return == 1)
{
    void (*f)(_nullable _out struct range *p) = maybe_range;
    struct range r;
    f(&r);
    f(NULL);
    return r.lo <= r.hi;
}

void known_param(_nullable _out int32_t *r)
{
    void (*f)(_nullable _out int32_t *p) = maybe_zero;
    f(r);
}

// The type does not say `_nullable _out`, the target does.
void known_plain_type(void)
{
    void (*f)(int32_t *p) = maybe_zero;
    f(NULL);
}

int32_t via_table(void)
{
    int32_t s;
    table.init(&s);
    table.init(NULL);
    return s;
}

// Where the target is not known, the argument goes behind its guard as the
// pointer's type says, so the `is_valid` must be of code that takes it there.
int32_t unknown(void (*h)(_nullable _out int32_t *p)
                    _refine((_slprop) _inline_pulse(
                        is_valid $(this) true
                            (pre_of Funcptr_maybe_zero.func_maybe_zero__fp)
                            (post_of Funcptr_maybe_zero.func_maybe_zero__fp))))
{
    h(NULL);
    int32_t s;
    h(&s);
    return s;
}

// Through a table entry whose field `_refine` says what the code does.
struct nops_valid {
    _refine((_slprop) _inline_pulse(
        is_valid $(this) true
            (pre_of Funcptr_maybe_zero.func_maybe_zero__fp)
            (post_of Funcptr_maybe_zero.func_maybe_zero__fp)))
    void (*get)(_nullable _out int32_t *p);
};

int32_t table_local(struct nops_valid *o)
{
    int32_t s;
    o->get(&s);
    o->get(NULL);
    return s;
}

// An array element goes over without the guard, so code that does not take
// it behind one is what it suits.
int32_t elem_init(void (*h)(_nullable _out int32_t *p)
                      _refine((_slprop) _inline_pulse(
                          is_valid $(this) true
                              (pre_of Funcptr_init_out.func_init_out__fp)
                              (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 7)
{
    int32_t a[2] = { 7, 8 };
    h(&a[1]);
    return a[0] + a[1];
}

void unknown_forward(void (*h)(_nullable _out int32_t *p)
                         _refine((_slprop) _inline_pulse(
                             is_valid $(this) true
                                 (pre_of Funcptr_maybe_zero.func_maybe_zero__fp)
                                 (post_of Funcptr_maybe_zero.func_maybe_zero__fp))),
                     _nullable _out int32_t *r)
{
    h(r);
}

int32_t use_unknown(_nullable _out int32_t *r)
{
    unknown_forward(maybe_zero, r);
    return unknown(maybe_zero);
}

// Must fail: `maybe_zero` says nothing about the value it writes.
int32_t known_local_bad(void)
    _ensures(return == 0)
{
    void (*f)(_nullable _out int32_t *p) = maybe_zero;
    int32_t s;
    f(&s);
    return s;
}

// Must fail: the field is overwritten.
int32_t known_field_bad(void)
    _ensures(return == 2)
{
    void (*f)(_nullable _out int32_t *p) = maybe_zero;
    struct pair q = { 1, 2 };
    f(&q.b);
    return q.b;
}

// Must fail: the refinement holds.
int32_t known_struct_bad(void)
    _ensures(return == 0)
{
    void (*f)(_nullable _out struct range *p) = maybe_range;
    struct range r;
    f(&r);
    return r.lo <= r.hi;
}

// Must fail: `init_out`'s parameter is not `_nullable`.
void known_not_nullable_bad(void)
{
    void (*f)(_out int32_t *status) = init_out;
    f(NULL);
}

// Must fail: nor does `maybe_zero`'s validity at an unknown target.
int32_t unknown_bad(void (*h)(_nullable _out int32_t *p)
                        _refine((_slprop) _inline_pulse(
                            is_valid $(this) true
                                (pre_of Funcptr_maybe_zero.func_maybe_zero__fp)
                                (post_of Funcptr_maybe_zero.func_maybe_zero__fp))))
    _ensures(return == 0)
{
    int32_t s;
    h(&s);
    return s;
}

// Must fail: `init_out` writes 0.
int32_t elem_init_bad(void (*h)(_nullable _out int32_t *p)
                          _refine((_slprop) _inline_pulse(
                              is_valid $(this) true
                                  (pre_of Funcptr_init_out.func_init_out__fp)
                                  (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 8)
{
    int32_t a[2] = { 7, 8 };
    h(&a[1]);
    return a[0] + a[1];
}

// Fails, though the program is right: the element goes over without the
// guard `maybe_zero` hands it back behind, which nothing then takes off (a
// limitation).
int32_t elem_maybe(void (*h)(_nullable _out int32_t *p)
                       _refine((_slprop) _inline_pulse(
                           is_valid $(this) true
                               (pre_of Funcptr_maybe_zero.func_maybe_zero__fp)
                               (post_of Funcptr_maybe_zero.func_maybe_zero__fp))))
{
    int32_t a[2] = { 7, 8 };
    h(&a[1]);
    return a[1];
}

// Must fail: the type says `_nullable`, but the code at the pointer,
// `init_out`, needs storage.
void unknown_null_bad(void (*h)(_nullable _out int32_t *p)
                          _refine((_slprop) _inline_pulse(
                              is_valid $(this) true
                                  (pre_of Funcptr_init_out.func_init_out__fp)
                                  (post_of Funcptr_init_out.func_init_out__fp))))
{
    h(NULL);
}

// Must fail: so it cannot be handed the caller's `r`, which may be null.
void unknown_forward_bad(void (*h)(_nullable _out int32_t *p)
                             _refine((_slprop) _inline_pulse(
                                 is_valid $(this) true
                                     (pre_of Funcptr_init_out.func_init_out__fp)
                                     (post_of Funcptr_init_out.func_init_out__fp))),
                         _nullable _out int32_t *r)
{
    h(r);
}

// Must fail: a callback whose type and code both need storage.
void unknown_not_nullable_bad(void (*h)(_out int32_t *status)
                                  _refine((_slprop) _inline_pulse(
                                      is_valid $(this) true
                                          (pre_of Funcptr_init_out.func_init_out__fp)
                                          (post_of Funcptr_init_out.func_init_out__fp))))
{
    h(NULL);
}
