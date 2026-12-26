#include "pal.h"
#include <stdint.h>

static const int32_t k = 1;

/* At the label `k` is the global, so `r == k` fails for a == 1; the `goto`
   leaves an arm declaring its own `k`, which must not stand for it. */
int32_t pick(int32_t a)
    _ensures(return == 1 || return == 7)
{
    int32_t r = 1;
    if (a == 1) { int32_t k = 7; r = k; goto out; }
out: _ensures(r == k)
    return r;
}
