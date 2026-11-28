#pragma once
#include <stdint.h>

/* other.c reaches this header through `inc`, a symlink to `parts`. Clang
   names the anonymous union by the place it is declared, so both spellings
   must name the one file. */
struct tagged
{
    uint32_t tag;
    union
    {
        uint32_t first;
        int32_t second;
    };
};
