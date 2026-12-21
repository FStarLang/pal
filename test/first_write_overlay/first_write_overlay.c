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

/* An element of an array member, or of an array in a struct member, of an
   `_out` union holding no value yet is refused, not left to fail in F*. */

union B {
    uint8_t b[4];
    uint32_t w;
};

void set_elem(_out union B *u)
{
    u->b[0] = 1;
}

struct Q {
    uint8_t c[2];
};

union C {
    struct Q q;
    uint32_t w;
};

void set_inner_elem(_out union C *u)
{
    u->q.c[0] = 1;
}
