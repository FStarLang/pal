#include "pal.h"
#include <stdint.h>

int32_t g;

void set_g(int32_t *v)
    _ensures(g == 1)
{
    (void)v;
    g = 1;
}

/* C calls `set_g(&c)` when `c` leaves the case, so the claim is false. */
int32_t cleanup_switch_bad(int32_t x)
    _requires(g == 0)
    _ensures(g == 0)
{
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: { int32_t c __attribute__((cleanup(set_g))) = 0; r = 1 + c; break; }
    default: r = 2; break;
    }
    return r;
}
