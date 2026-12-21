#include "pal.h"
#include <stdint.h>

struct __attribute__((packed)) S_anon_range { uint8_t lo; uint32_t hi; };

static uint32_t local(void)
{
    struct __attribute__((packed)) item { uint8_t lo; uint32_t hi; } x = { 1, 2 };
    return (uint32_t)sizeof(x) + x.lo + x.hi - 3;
}

uint32_t size_of_named(void) _ensures(return == 10)
{
    return (uint32_t)sizeof(struct S_anon_range) + local();
}
