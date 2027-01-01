#include "pal.h"
#include <stdint.h>
#include "inl.h"

/* See set7 in contract_redeclarations.c (expected to fail). */
void set8(_out uint32_t *p)
{
    *p = 9;
}

#include "late.h"

/* See inl_x in contract_redeclarations.c. */
inline void inl_x(_out _refine(*this == 7) uint32_t *p);
inline void inl_y(_out _refine(*this == 7) uint32_t *p);
