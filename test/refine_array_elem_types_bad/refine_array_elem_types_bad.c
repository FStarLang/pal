#include "pal.h"
#include <stddef.h>
#include <stdint.h>

/* #716: each function breaks what the element type of an array says. */
typedef _refine(this < 5) uint32_t small;

struct _refine(this.n < 5) box { uint32_t n; };
struct outer { struct box b; uint32_t m; };

uint32_t first(_array small *a) _requires(a._length == 2) _ensures(return < 5)
{
    return a[0];
}

uint32_t too_strong(_array small *a) _requires(a._length == 2) _ensures(return < 4)
{
    return a[0];
}

void writes(_array small *a) _requires(a._length == 2)
{
    a[1] = 5;
}

void writes_embedded(_array struct outer *a) _requires(a._length == 2)
{
    a[1].b.n = 5;
}

void writes_loop(_array small *a, size_t n) _requires(a._length == n)
{
    for (size_t i = 0; i < n; i++)
        _invariant(_live(*a) && _live(i) && i <= n)
        _invariant(a._length == n)
    {
        a[i] = 5;
    }
}

void fills(_out _array small *a) _requires(a._length == 2)
{
    a[0] = 1;
    a[1] = 5;
}

uint32_t passes(_array uint32_t *a) _requires(a._length == 2)
{
    return first(a);
}

uint32_t literal(void)
{
    uint32_t a[2] = {1, 5};
    return first(a);
}

uint32_t cells(uint32_t x)
{
    uint32_t a[2];
    a[0] = x;
    a[1] = 2;
    return first(a);
}
