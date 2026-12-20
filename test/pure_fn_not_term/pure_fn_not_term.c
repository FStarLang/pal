#include "pal.h"
#include <stdint.h>

/* A `_pure` function whose body is not one expression is an ordinary
   function: PAL warns at it, not only where a specification calls it. */
_pure uint32_t f(uint32_t n)
{
    uint32_t c = 0;
    for (uint32_t i = 0; i < n; i++)
        _invariant(i <= n && c == i)
    {
        c++;
    }
    return c;
}

uint32_t g(uint32_t n)
    _ensures(return == f(n))
{
    return f(n);
}
