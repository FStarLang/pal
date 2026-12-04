// A struct or union declared inside a function is the same type at file scope,
// under a name of its own: two functions may each declare `struct item`, and
// an anonymous one is fine too.
#include <stdint.h>
#include "pal.h"

uint64_t
sum_pair(uint64_t a, uint64_t b)
    _requires(a <= 1000 && b <= 1000)
    _ensures(return == a + b)
{
    struct item { uint64_t x; uint64_t y; } v = { .x = a, .y = b };
    return v.x + v.y;
}

uint32_t
first_word(uint32_t a)
    _ensures(return == a)
{
    struct item { uint32_t w; };
    struct item it = { a };
    return it.w;
}

uint32_t
tagged(uint32_t kind, uint64_t payload)
    _ensures(return == kind)
{
    struct {
        uint32_t kind;
        union { uint64_t word; uint32_t half; } body;
    } m = { .kind = kind, .body = { .word = payload } };
    return m.kind;
}

uint64_t
forward(uint64_t a)
    _ensures(return == a)
{
    struct later;
    struct later { uint64_t v; } l;
    l.v = a;
    return l.v;
}
