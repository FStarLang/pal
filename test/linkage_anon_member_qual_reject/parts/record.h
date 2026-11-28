#pragma once
#include <stdint.h>

#ifndef SECOND_TYPE
#define SECOND_TYPE int32_t
#endif

/* Reached through two include spellings, as in linkage_anon_member_path,
   but other.c const-qualifies a member of the anonymous union. The layout
   and the translation are the same, but the C types are not compatible
   (C11 6.2.7), so linkage must still reject the pair. */
struct tagged
{
    uint32_t tag;
    union
    {
        uint32_t first;
        SECOND_TYPE second;
    };
};
