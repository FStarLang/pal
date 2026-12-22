// A function with an `_out` parameter used as a function pointer (#638, #410).

#include "pal.h"
#include <stdint.h>

void init_out(_out int32_t *status)
    _ensures(*status == 0)
{
    *status = 0;
}

int32_t call_out(void)
    _ensures(return == 0)
{
    void (*f)(_out int32_t *status) = init_out;
    int32_t s;
    f(&s);
    return s;
}

int32_t copy_to(_out int32_t *dst, int32_t v)
    _ensures(*dst == v && return == 0)
{
    *dst = v;
    return 0;
}

// `s` is read before its storage is handed over.
int32_t call_same_local(void)
    _ensures(return == 5)
{
    int32_t (*f)(int32_t *dst, int32_t v) = copy_to;
    int32_t s = 5;
    f(&s, s);
    return s;
}

struct ops {
    void (*init)(int32_t *status);
};

const struct ops my_ops = { .init = init_out };

// Must fail: the call gives only what `init_out` ensures.
int32_t call_out_bad(void)
    _ensures(return == 1)
{
    void (*f)(_out int32_t *status) = init_out;
    int32_t s;
    f(&s);
    return s;
}

// Must fail: a written local does not keep its value across the call.
int32_t call_written_bad(void)
    _ensures(return == 5)
{
    void (*f)(int32_t *status) = init_out;
    int32_t s = 5;
    f(&s);
    return s;
}
