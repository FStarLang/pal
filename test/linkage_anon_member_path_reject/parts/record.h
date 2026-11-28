#pragma once
#include <stdint.h>

#ifndef SECOND_TYPE
#define SECOND_TYPE int32_t
#endif

/* Reached through different include paths, as in linkage_anon_member_path,
   but other.c widens the anonymous member, so the layouts differ. */
struct tagged
{
    uint32_t tag;
    union
    {
        uint32_t first;
        SECOND_TYPE second;
    };
};
