#include "pal.h"
#include <stdint.h>

/* Each record below is translated under a generated name that other.c gives
   to a record with the same members but a packed layout. PAL merges records
   by name, so it must reject the pair: merged, one file's `sizeof` would be
   the other's. */

struct S {
    uint32_t kind;
    struct { uint8_t lo; uint32_t hi; } range;
};

static uint32_t local(void)
{
    struct item { uint8_t lo; uint32_t hi; } x = { 1, 2 };
    return (uint32_t)sizeof(x) + x.lo + x.hi - 3;
}

uint32_t size_of_range(void) _ensures(return == 16)
{
    return (uint32_t)sizeof(((struct S *)0)->range) + local();
}
