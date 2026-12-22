// A `_nullable _out` parameter through a function pointer is refused (#638).

#include "pal.h"
#include <stddef.h>
#include <stdint.h>

void maybe_zero(_nullable _out int32_t *p)
{
    if (p != NULL) {
        *p = 0;
    }
}

void call_nullable(void)
{
    void (*f)(int32_t *p) = maybe_zero;
    f(NULL);
}
