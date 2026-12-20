#include "pal.h"
#include <stdint.h>

/* #621: an `_out` overlay union is still refused, not tracked as a slot. */

typedef union _overlay {
    uint32_t a;
    uint8_t bytes[4];
} OV;

void overlay_whole(_out OV *u)
{
    *u = (OV){ .a = 1 };
}
