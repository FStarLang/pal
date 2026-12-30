#include "pal.h"
#include <stdint.h>

/* Calls drop variadic arguments, so a `_pure` variadic function would return
   the same value for `vsum(1u, 5u)` and `vsum(1u, 6u)` (issue #666). */
_pure uint32_t vsum(uint32_t n, ...);

void different_arguments(void)
{
    uint32_t a = vsum(1u, 5u);
    uint32_t b = vsum(1u, 6u);
    _assert(a == b); /* false */
}

void call_in_spec(void)
{
    _assert(vsum(1u, 5u) == vsum(1u, 6u));
}

/* `_pure` on only one of the declarations. */
uint32_t later(uint32_t n, ...);
_pure uint32_t later(uint32_t n, ...);

_pure uint32_t defined(uint32_t n, ...)
{
    return n;
}

_pal_admit _pure uint32_t admitted(uint32_t n, ...)
{
    return n;
}
