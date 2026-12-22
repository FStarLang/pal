#include "pal.h"
#include <stdint.h>

/* Issue #614: a struct of more than eight fields has its field focus and
   storage carve proved piece by piece. One struct with scalar, array and
   padding pieces, and one packed struct with unaligned pieces. */
struct S {
    uint32_t f0;
    uint32_t f1;
    uint32_t f2;
    uint32_t f3;
    uint32_t f4;
    uint32_t f5;
    uint32_t f6;
    uint32_t f7;
    uint16_t pair[3];
};

uint32_t get(struct S *s)
  _ensures(return == s->f0)
{
    return s->f0;
}

struct __attribute__((packed)) P {
    uint8_t tag;
    uint32_t b0;
    uint32_t b1;
    uint32_t b2;
    uint32_t b3;
    uint32_t b4;
    uint32_t b5;
    uint32_t b6;
    uint32_t b7;
};

uint32_t get_packed(struct P *p)
  _ensures(return == p->b7)
{
    return p->b7;
}
