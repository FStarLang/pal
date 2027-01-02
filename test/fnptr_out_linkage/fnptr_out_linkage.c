// Objects declared through a typedef or `__typeof__` in one place and with
// their type written out in another (#638). Whether the parameters' `_out` is
// written in both or not, it is the same type.

#include "fnptr_out_linkage.h"

int32_t reads(int32_t *x)
{
    return *x;
}

void init_out(_out int32_t *s)
{
    *s = 0;
}

int32_t (*tbl[2])(int32_t *x) = { reads, reads };
void (*out_tbl[2])(_out int32_t *s) = { init_out, init_out };
int32_t (*g_cb)(int32_t *x) = reads;
void (*g_out)(_out int32_t *s) = init_out;
