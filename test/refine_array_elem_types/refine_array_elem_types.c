#include "pal.h"
#include <stddef.h>
#include <stdint.h>

/* #716: what an array's element type says holds of each element, whether it is
   on a typedef of a scalar, on a struct the element embeds, or on a typedef of
   the element's struct. */
typedef _refine(this < 5) uint32_t small;

struct _refine(this.n < 5) box { uint32_t n; };
struct outer { struct box b; uint32_t m; };
struct _refine(this.m < 9) both { struct box b; uint32_t m; };

struct pair { uint32_t lo; uint32_t hi; };
typedef _refine(this.lo <= this.hi) struct pair range;

uint32_t first(_array small *a) _requires(a._length == 2) _ensures(return < 5)
{
    return a[0];
}

uint32_t embedded(_array const struct outer *a, size_t i)
    _requires(i < a._length)
    _ensures(return < 5)
{
    return a[i].b.n;
}

uint32_t declared_and_embedded(_array struct both *a)
    _requires(a._length == 2)
    _ensures(return < 13)
{
    return a[1].b.n + a[1].m;
}

uint32_t width(_array range *a, size_t i) _requires(i < a._length)
{
    return a[i].hi - a[i].lo;
}

/* A write keeps it, and so does a loop. */
void clear(_array small *a, size_t n)
    _requires(a._length == n)
    _ensures(a._length == n)
{
    for (size_t i = 0; i < n; i++)
        _invariant(_live(*a) && _live(i) && i <= n)
        _invariant(a._length == n)
    {
        a[i] = 4;
    }
}

void set_embedded(_array struct outer *a, uint32_t x)
    _requires(a._length == 2 && x < 5)
{
    a[1].b.n = x;
}

uint32_t largest(_array small *a, size_t n)
    _requires(a._length == n)
    _ensures(return < 5)
{
    uint32_t m = 0;
    for (size_t i = 0; i < n; i++)
        _invariant(_live(*a) && _live(i) && _live(m) && i <= n)
        _invariant(a._length == n && m < 5)
    {
        if (a[i] > m)
            m = a[i];
    }
    return m;
}

/* An `_out` array has it once every element is written. */
void fill(_out _array small *a)
    _requires(a._length == 2)
    _ensures(a._length == 2)
{
    a[0] = 1;
    a[1] = 4;
}

/* Callers prove it and get it back. */
uint32_t passes(_array small *a) _requires(a._length == 2) _ensures(return < 5)
{
    clear(a, 2);
    return first(a);
}

uint32_t fills(void) _ensures(return < 5)
{
    uint32_t a[2];
    fill(a);
    return a[1];
}

void maybe(_nullable _array small *a) { }

void passes_maybe(_nullable _array small *a)
{
    maybe(a);
}

/* A local array does, filled by a callee, a literal or a write at a time. */
uint32_t caller(void) _ensures(return < 5)
{
    small a[2];
    fill(a);
    return first(a);
}

uint32_t literal(void) _ensures(return < 5)
{
    small a[2] = {1, 4};
    return first(a);
}

uint32_t cells(uint32_t x) _requires(x < 5) _ensures(return < 5)
{
    small a[2];
    a[0] = x;
    a[1] = 2;
    return first(a);
}
