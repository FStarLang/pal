// A table built in another file, from a function declared in a header.

#include "fnptr_out_param_diag.h"

const struct hops htable = { .init = init_out };

// `fnptr_out_param_diag.c` has these with `_out` on the parameter.
struct dops {
    void (*init)(int32_t *s);
};

extern void (*g_dout)(int32_t *s);

typedef void (*link_plain)(int32_t *s);
typedef link_plain chain_t;

struct cops {
    chain_t init;
};

struct tops {
    __typeof__(init_out) *init;
};

extern void (*g_tout)(int32_t *s);

extern void (*g_nest)(void (*inner)(_out int32_t *x), void (*h)(int32_t *y));
typedef void (*hop_out)(_out int32_t *s);
extern hop_out g_arr[2];
