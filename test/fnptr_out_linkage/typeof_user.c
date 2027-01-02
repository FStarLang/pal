#include "fnptr_out_linkage.h"

extern __typeof__(reads) *g_cb;
extern __typeof__(init_out) *g_out;

int32_t twice(int32_t *x)
    _ensures(return == *x)
{
    return reads(x);
}
