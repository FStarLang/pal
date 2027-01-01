/* #723: lending one element of an array proves nothing about the others, and
   the element has to exist, hold a value and be lent only once. */
#include "pal.h"
#include <stddef.h>
#include <stdint.h>

void set(int32_t *p) _ensures(*p == 1) { *p = 1; }
void init(_out int32_t *p) _ensures(*p == 1) { *p = 1; }
void swap(int32_t *p, int32_t *q);

void other_element(_array int32_t *b)
    _requires(b._length == 4)
    _ensures(b[1] == 1)
{
    set(b);
}

void maybe_empty(_array int32_t *b, size_t n)
    _requires(b._length == n)
{
    set(b);
}

void past_the_end(_array int32_t *b, uint32_t i)
    _requires(b._length == 4 && i <= 4)
{
    set(b + i);
}

void walked_past(_array int32_t *b)
    _requires(b._length == 4)
{
    b += 4;
    set(b);
}

void no_value(void)
{
    int32_t b[4];
    set(b);
}

int32_t still_unwritten(void)
{
    int32_t b[4];
    init(b);
    return b[1];
}

void same_twice(_array int32_t *b)
    _requires(b._length == 4)
{
    swap(b, b);
}

static int32_t g[4];

void other_global(void)
    _ensures(g[1] == 1)
{
    set(g);
}

// Four bytes on is the next element, not the fourth.
void cast_offset_param(_array int32_t *b)
    _requires(b._length == 8 && b[1] == 0)
    _ensures(b[1] == 0)
{
    set((int32_t *)((char *)b + 4));
}

void cast_offset_local(void)
{
    int32_t b[8] = {0};
    set((int32_t *)((char *)b + 4));
    int32_t x = b[1];
    _assert(x == 0);
}

void cast_offset_global(void)
    _requires(g[1] == 0)
    _ensures(g[1] == 0)
{
    set((int32_t *)((char *)g + 4));
}
