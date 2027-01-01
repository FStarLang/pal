// Calls into an `_out` parameter through a pointer whose target is not known
// here (#638). The pointer's type says which arguments are storage, and the
// `is_valid` the contract hands in says what the code does.

#include "fnptr_out_unknown.h"
#include <stddef.h>

void init_out(_out int32_t *status)
{
    *status = 0;
}

int32_t copy_to(_out int32_t *dst, int32_t v)
    _ensures(*dst == v && return == 0)
{
    *dst = v;
    return 0;
}

void set_null(_out int32_t **pp)
    _ensures(*pp == NULL)
{
    *pp = NULL;
}

// Writes nothing: storage handed to it stays storage.
void skip(_plain int32_t *status)
{
}

int32_t reads(int32_t *status)
    _ensures(return == *status)
{
    return *status;
}

typedef void (*init_fp)(_out int32_t *status);
typedef void init_fn(_out int32_t *status);

void one_out(_out int32_t *status)
    _ensures(*status == 1)
{
    *status = 1;
}

void set_one(_out init_fp *pp)
{
    *pp = one_out;
}

struct pair {
    int32_t a;
    int32_t b;
};

#define FILL(fp, x) (fp)(&(x))

int32_t into_local(void (*f)(_out int32_t *status)
                       _refine((_slprop) _inline_pulse(
                           is_valid $(this) true
                               (pre_of Funcptr_init_out.func_init_out__fp)
                               (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 0)
{
    int32_t s;
    f(&s);
    return s;
}

// A value held in `s` is given up first.
int32_t into_written_local(void (*f)(_out int32_t *status)
                               _refine((_slprop) _inline_pulse(
                                   is_valid $(this) true
                                       (pre_of Funcptr_init_out.func_init_out__fp)
                                       (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 0)
{
    int32_t s = 5;
    f(&s);
    return s;
}

void into_param(void (*f)(_out int32_t *status)
                    _refine((_slprop) _inline_pulse(
                        is_valid $(this) true
                            (pre_of Funcptr_init_out.func_init_out__fp)
                            (post_of Funcptr_init_out.func_init_out__fp))),
                _out int32_t *r)
    _ensures(*r == 0)
{
    f(r);
}

int32_t into_field(void (*f)(_out int32_t *status)
                       _refine((_slprop) _inline_pulse(
                           is_valid $(this) true
                               (pre_of Funcptr_init_out.func_init_out__fp)
                               (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 1)
{
    struct pair p = { 1, 2 };
    f(&p.b);
    return p.a + p.b;
}

int32_t into_elem(void (*f)(_out int32_t *status)
                      _refine((_slprop) _inline_pulse(
                          is_valid $(this) true
                              (pre_of Funcptr_init_out.func_init_out__fp)
                              (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 7)
{
    int32_t a[2] = { 7, 8 };
    f(&a[1]);
    return a[0] + a[1];
}

void into_param_field(void (*f)(_out int32_t *status)
                          _refine((_slprop) _inline_pulse(
                              is_valid $(this) true
                                  (pre_of Funcptr_init_out.func_init_out__fp)
                                  (post_of Funcptr_init_out.func_init_out__fp))),
                      struct pair *p)
    _ensures(p->a == _old(p->a) && p->b == 0)
{
    f(&p->b);
}

// `s` is read for `v` before its storage is handed over for `dst`.
int32_t value_then_storage(int32_t (*g)(_out int32_t *dst, int32_t v)
                               _refine((_slprop) _inline_pulse(
                                   is_valid $(this) true
                                       (pre_of Funcptr_copy_to.func_copy_to__fp)
                                       (post_of Funcptr_copy_to.func_copy_to__fp))))
    _ensures(return == 5)
{
    int32_t s = 5;
    int32_t r = g(&s, s);
    return r + s;
}

int32_t into_pointer(void (*f)(_out int32_t **pp)
                         _refine((_slprop) _inline_pulse(
                             is_valid $(this) true
                                 (pre_of Funcptr_set_null.func_set_null__fp)
                                 (post_of Funcptr_set_null.func_set_null__fp))))
    _ensures(return == 1)
{
    int32_t *q;
    f(&q);
    return q == NULL;
}

int32_t via_fp_typedef(init_fp f
                           _refine((_slprop) _inline_pulse(
                               is_valid $(this) true
                                   (pre_of Funcptr_init_out.func_init_out__fp)
                                   (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 0)
{
    int32_t s;
    f(&s);
    return s;
}

int32_t via_fn_typedef(init_fn *f
                           _refine((_slprop) _inline_pulse(
                               is_valid $(this) true
                                   (pre_of Funcptr_init_out.func_init_out__fp)
                                   (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 0)
{
    int32_t s;
    f(&s);
    return s;
}

int32_t via_macro(void (*f)(_out int32_t *status)
                      _refine((_slprop) _inline_pulse(
                          is_valid $(this) true
                              (pre_of Funcptr_init_out.func_init_out__fp)
                              (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 0)
{
    int32_t s;
    FILL(f, s);
    return s;
}

int32_t in_nested_scope(void (*f)(_out int32_t *status)
                            _refine((_slprop) _inline_pulse(
                                is_valid $(this) true
                                    (pre_of Funcptr_init_out.func_init_out__fp)
                                    (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 0)
{
    int32_t r;
    {
        int32_t s;
        f(&s);
        r = s;
    }
    return r;
}

int32_t in_branch(void (*f)(_out int32_t *status)
                      _refine((_slprop) _inline_pulse(
                          is_valid $(this) true
                              (pre_of Funcptr_init_out.func_init_out__fp)
                              (post_of Funcptr_init_out.func_init_out__fp))),
                  int32_t k)
    _ensures(return == 0)
{
    int32_t s;
    if (k > 0) {
        f(&s);
        return s;
    }
    switch (k) {
    case 0:
        f(&s);
        break;
    default:
        s = 0;
        break;
    }
    return s;
}

int32_t in_cond(int32_t (*g)(_out int32_t *dst, int32_t v)
                    _refine((_slprop) _inline_pulse(
                        is_valid $(this) true
                            (pre_of Funcptr_copy_to.func_copy_to__fp)
                            (post_of Funcptr_copy_to.func_copy_to__fp))),
                int32_t k)
    _ensures(return == 0)
{
    int32_t s;
    return k > 0 ? g(&s, 3) : 0;
}

int32_t in_loop(void (*f)(_out int32_t *status)
                    _refine((_slprop) _inline_pulse(
                        is_valid $(this) true
                            (pre_of Funcptr_init_out.func_init_out__fp)
                            (post_of Funcptr_init_out.func_init_out__fp))),
                int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == 0)
{
    int32_t s = 7;
    for (int32_t i = 0; i < n; i++)
        _invariant(0 <= i && i <= n && (i == 0 || s == 0))
    {
        f(&s);
    }
    return s;
}

// `s` is storage in one operand of `||`, and holds a value either way.
int32_t in_or(int32_t (*g)(_out int32_t *dst, int32_t v)
                  _refine((_slprop) _inline_pulse(
                      is_valid $(this) true
                          (pre_of Funcptr_copy_to.func_copy_to__fp)
                          (post_of Funcptr_copy_to.func_copy_to__fp))),
              int32_t k)
    _ensures(return == 1)
{
    int32_t s = 0;
    int32_t r = 0;
    if (k > 0 || g(&s, 7) == 0) {
        r = 1;
    }
    return s == 7 ? r : r;
}

int32_t in_goto(int32_t (*g)(_out int32_t *dst, int32_t v)
                    _refine((_slprop) _inline_pulse(
                        is_valid $(this) true
                            (pre_of Funcptr_copy_to.func_copy_to__fp)
                            (post_of Funcptr_copy_to.func_copy_to__fp))),
                int32_t k)
    _ensures(return == 2)
{
    int32_t s;
    if (k > 0)
        goto done;
    g(&s, 2);
    return s;
done:
    return 2;
}

// The validity is handed on, and a function decayed to an address brings
// its own.
int32_t relay(void (*f)(_out int32_t *status)
                  _refine((_slprop) _inline_pulse(
                      is_valid $(this) true
                          (pre_of Funcptr_init_out.func_init_out__fp)
                          (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 0)
{
    return into_local(f);
}

int32_t use_callbacks(void)
    _ensures(return == 5)
{
    int32_t r = relay(init_out);
    int32_t t = value_then_storage(copy_to);
    return r + t + into_pointer(set_null) - 1;
}

// Must fail: the callback ensures 0.
int32_t into_local_bad(void (*f)(_out int32_t *status)
                           _refine((_slprop) _inline_pulse(
                               is_valid $(this) true
                                   (pre_of Funcptr_init_out.func_init_out__fp)
                                   (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 1)
{
    int32_t s;
    f(&s);
    return s;
}

// Must fail: the value written before the call does not survive it.
int32_t into_written_local_bad(void (*f)(_out int32_t *status)
                                   _refine((_slprop) _inline_pulse(
                                       is_valid $(this) true
                                           (pre_of Funcptr_init_out.func_init_out__fp)
                                           (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 5)
{
    int32_t s = 5;
    f(&s);
    return s;
}

// Must fail: `*r` is 0 afterwards.
void into_param_bad(void (*f)(_out int32_t *status)
                        _refine((_slprop) _inline_pulse(
                            is_valid $(this) true
                                (pre_of Funcptr_init_out.func_init_out__fp)
                                (post_of Funcptr_init_out.func_init_out__fp))),
                    _out int32_t *r)
    _ensures(*r == 1)
{
    f(r);
}

// Must fail: the field is overwritten.
int32_t into_field_bad(void (*f)(_out int32_t *status)
                           _refine((_slprop) _inline_pulse(
                               is_valid $(this) true
                                   (pre_of Funcptr_init_out.func_init_out__fp)
                                   (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 3)
{
    struct pair p = { 1, 2 };
    f(&p.b);
    return p.a + p.b;
}

// Must fail: `copy_to` writes `v`, the old `s`.
int32_t value_then_storage_bad(int32_t (*g)(_out int32_t *dst, int32_t v)
                                   _refine((_slprop) _inline_pulse(
                                       is_valid $(this) true
                                           (pre_of Funcptr_copy_to.func_copy_to__fp)
                                           (post_of Funcptr_copy_to.func_copy_to__fp))))
    _ensures(return == 6)
{
    int32_t s = 5;
    int32_t r = g(&s, s);
    return r + s;
}

// Must fail: `copy_to` returns 0.
int32_t in_cond_bad(int32_t (*g)(_out int32_t *dst, int32_t v)
                        _refine((_slprop) _inline_pulse(
                            is_valid $(this) true
                                (pre_of Funcptr_copy_to.func_copy_to__fp)
                                (post_of Funcptr_copy_to.func_copy_to__fp))),
                    int32_t k)
    _ensures(return == 3)
{
    int32_t s;
    return k > 0 ? g(&s, 3) : 3;
}

// Must fail: every iteration writes 0.
int32_t in_loop_bad(void (*f)(_out int32_t *status)
                        _refine((_slprop) _inline_pulse(
                            is_valid $(this) true
                                (pre_of Funcptr_init_out.func_init_out__fp)
                                (post_of Funcptr_init_out.func_init_out__fp))),
                    int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == 7)
{
    int32_t s = 7;
    for (int32_t i = 0; i < n; i++)
        _invariant(0 <= i && i <= n && (i == 0 || s == 0))
    {
        f(&s);
    }
    return s;
}

// Must fail: `copy_to` returns 0, so the condition holds.
int32_t in_or_bad(int32_t (*g)(_out int32_t *dst, int32_t v)
                      _refine((_slprop) _inline_pulse(
                          is_valid $(this) true
                              (pre_of Funcptr_copy_to.func_copy_to__fp)
                              (post_of Funcptr_copy_to.func_copy_to__fp))),
                  int32_t k)
    _ensures(return == 0)
{
    int32_t s = 0;
    int32_t r = 0;
    if (k > 0 || g(&s, 7) == 0) {
        r = 1;
    }
    return s == 7 ? r : r;
}

// A callback parameter the body changed is called through its new value
// (#752), into storage as through any other.
int32_t reassigned(init_fp f
                       _refine((_slprop) _inline_pulse(
                           is_valid $(this) true
                               (pre_of Funcptr_init_out.func_init_out__fp)
                               (post_of Funcptr_init_out.func_init_out__fp))),
                   init_fp g
                       _refine((_slprop) _inline_pulse(
                           is_valid $(this) true
                               (pre_of Funcptr_one_out.func_one_out__fp)
                               (post_of Funcptr_one_out.func_one_out__fp))))
    _ensures(return == 1)
{
    f = g;
    int32_t s;
    f(&s);
    return s;
}

// Must fail: `f` holds `one_out` at the call.
int32_t reassigned_bad(init_fp f
                           _refine((_slprop) _inline_pulse(
                               is_valid $(this) true
                                   (pre_of Funcptr_init_out.func_init_out__fp)
                                   (post_of Funcptr_init_out.func_init_out__fp))),
                       init_fp g
                           _refine((_slprop) _inline_pulse(
                               is_valid $(this) true
                                   (pre_of Funcptr_one_out.func_one_out__fp)
                                   (post_of Funcptr_one_out.func_one_out__fp))))
    _ensures(return == 0)
{
    f = g;
    int32_t s;
    f(&s);
    return s;
}

// Must fail: `f` may hold `one_out`.
int32_t reassigned_in_if_bad(init_fp f
                                 _refine((_slprop) _inline_pulse(
                                     is_valid $(this) true
                                         (pre_of Funcptr_init_out.func_init_out__fp)
                                         (post_of Funcptr_init_out.func_init_out__fp))),
                             init_fp g
                                 _refine((_slprop) _inline_pulse(
                                     is_valid $(this) true
                                         (pre_of Funcptr_one_out.func_one_out__fp)
                                         (post_of Funcptr_one_out.func_one_out__fp))),
                             int32_t k)
    _ensures(return == 0)
{
    if (k > 0)
        f = g;
    int32_t s;
    f(&s);
    return s;
}

// Must fail: nothing says what `set_one` left in `f`.
int32_t reassigned_by_call_bad(init_fp f
                                   _refine((_slprop) _inline_pulse(
                                       is_valid $(this) true
                                           (pre_of Funcptr_init_out.func_init_out__fp)
                                           (post_of Funcptr_init_out.func_init_out__fp))))
    _ensures(return == 0)
{
    set_one(&f);
    int32_t s;
    f(&s);
    return s;
}

// Must fail: nor what `w` left there.
int32_t reassigned_through_bad(init_fp f
                                   _refine((_slprop) _inline_pulse(
                                       is_valid $(this) true
                                           (pre_of Funcptr_init_out.func_init_out__fp)
                                           (post_of Funcptr_init_out.func_init_out__fp))),
                               void (*w)(_out init_fp *pp)
                                   _refine((_slprop) _inline_pulse(
                                       is_valid $(this) true
                                           (pre_of Funcptr_set_one.func_set_one__fp)
                                           (post_of Funcptr_set_one.func_set_one__fp))))
    _ensures(return == 0)
{
    w(&f);
    int32_t s;
    f(&s);
    return s;
}

// Must fail: the type says `_out`, but code that writes nothing leaves the
// storage it was handed unreadable.
int32_t skip_bad(void (*f)(_out int32_t *status)
                     _refine((_slprop) _inline_pulse(
                         is_valid $(this) true
                             (pre_of Funcptr_skip.func_skip__fp)
                             (post_of Funcptr_skip.func_skip__fp))))
{
    int32_t s;
    f(&s);
    return s;
}

// Must fail: nor does it fill the caller's own `_out` parameter.
void skip_param_bad(void (*f)(_out int32_t *status)
                        _refine((_slprop) _inline_pulse(
                            is_valid $(this) true
                                (pre_of Funcptr_skip.func_skip__fp)
                                (post_of Funcptr_skip.func_skip__fp))),
                    _out int32_t *r)
{
    f(r);
}

// Must fail: `reads` needs a value where the type hands over storage.
int32_t reads_bad(int32_t (*f)(_out int32_t *status)
                      _refine((_slprop) _inline_pulse(
                          is_valid $(this) true
                              (pre_of Funcptr_reads.func_reads__fp)
                              (post_of Funcptr_reads.func_reads__fp))))
{
    int32_t s = 3;
    return f(&s);
}

// Only so that `Funcptr_skip`, `Funcptr_reads`, `Funcptr_one_out` and
// `Funcptr_set_one` are emitted.
void take_addresses(void)
{
    void (*f)(_plain int32_t *status) = skip;
    int32_t (*g)(int32_t *status) = reads;
    init_fp h = one_out;
    void (*k)(_out init_fp *pp) = set_one;
}
