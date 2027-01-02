// A function converted to a function-pointer type that disagrees with it on
// `_out` is reported (#638), wherever the conversion is written. C does not
// see the annotation, so this is a warning.

#include "fnptr_out_param_diag.h"
#include <stddef.h>

void init_out(_out int32_t *status)
{
    *status = 0;
}

int32_t reads(int32_t *status)
    _ensures(return == *status)
{
    return *status;
}

static void init_static(_out int32_t *status)
{
    *status = 0;
}

int32_t copy_to(int32_t v, _out int32_t *dst)
{
    *dst = v;
    return 0;
}

void maybe_zero(_nullable _out int32_t *p)
{
    if (p != NULL) {
        *p = 0;
    }
}

// Converted only where the types agree.
void match_out(_out int32_t *status)
{
    *status = 0;
}

int32_t get_zero(_out int32_t *r)
{
    *r = 0;
    return 0;
}

typedef void (*plain_fp)(int32_t *status);
typedef void (*out_fp)(_out int32_t *status);
typedef void out_fn(_out int32_t *status);
typedef int32_t get_fn(_out int32_t *r);

struct ops {
    void (*init)(int32_t *status);
    int32_t (*get)(_out int32_t *r);
};

const struct ops table = { .init = init_out, .get = reads };

void register_cb(void (*cb)(int32_t *status))
{
}

void register_out(void (*cb)(_out int32_t *status))
{
}

void conversions(int32_t k)
{
    void (*f)(int32_t *status) = init_out;
    int32_t (*g)(_out int32_t *status) = reads;
    f = &init_out;
    f = (init_static);
    f = k > 0 ? init_out : init_static;
    f = (void (*)(int32_t *status))init_out;
    plain_fp h = init_out;
    get_fn *i = reads;
    int32_t (*j)(int32_t v, int32_t *dst) = copy_to;
    f = maybe_zero;
    register_cb(init_out);
}

plain_fp returned(void)
{
    return init_static;
}

void agreeing(void)
{
    void (*f)(_out int32_t *status) = match_out;
    out_fp g = &match_out;
    out_fn *h = (match_out);
    register_out(match_out);
    int32_t (*k)(_out int32_t *r) = get_zero;
}

void (*get_out(void))(_out int32_t *status)
{
    return match_out;
}

// Refused as a direct call would be: `s` is initialised in one arm only.
int32_t in_cond(int32_t (*g)(_out int32_t *r)
                    _refine((_slprop) _inline_pulse(
                        is_valid $(this) true
                            (pre_of Funcptr_get_zero.func_get_zero__fp)
                            (post_of Funcptr_get_zero.func_get_zero__fp))),
                int32_t k)
{
    int32_t s;
    int32_t r = k > 0 ? g(&s) : 0;
    return r;
}

// Defined again in `hops.c`, where the parameter is not `_out`.
struct dops {
    void (*init)(_out int32_t *s);
};

void (*g_dout)(_out int32_t *s) = init_out;

// Defined again in `hops.c`, and spelled another way there: `chain_t` through
// a typedef that is not `_out`, `tops` with `__typeof__`, which shows no
// `_out`, and `g_tout` without the typedef it is declared with here.
typedef void (*link_out)(_out int32_t *s);
typedef link_out chain_t;

struct cops {
    chain_t init;
};

struct tops {
    void (*init)(_out int32_t *s);
};

out_fp g_tout = init_out;

// Declared again in `hops.c`, spelled another way but agreeing on `_out`: a
// parameter's parameter through a typedef, and an array of function pointers.
void (*g_nest)(out_fp inner, void (*h)(int32_t *y));
void (*g_arr[2])(_out int32_t *s);
