#pragma once
#include <stdint.h>

#ifndef SECOND_TYPE
#define SECOND_TYPE int32_t
#endif

/* Both units include this header by one spelling, but other.c
   const-qualifies a member of the anonymous union. The C types are not
   compatible (C11 6.2.7). An anonymous member's own member types are part
   of its parent's linkage signature, so linkage must reject the pair. */
struct tagged
{
    uint32_t tag;
    union
    {
        uint32_t first;
        SECOND_TYPE second;
    };
};
