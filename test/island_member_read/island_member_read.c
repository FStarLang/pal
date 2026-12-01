#include "pal.h"
#include <stdint.h>

typedef union word {
    struct { int32_t lo; uint32_t hi; };
    uint64_t bits;
} word;

/* A request header's status: a tagged union (an island) inside an overlay
   union's struct member, reached through a pointer to the outer struct. */
struct req {
    union _overlay {
        struct { uint32_t tag; word status; };
        uint64_t raw[2];
    };
    uint32_t tail;
};

/* Passed by value, so `word` keeps its tagged model and `status` is an
   island. */
void put_status(struct req *p, word w)
{
    p->status = w;
}

/* A field of the island's first member is read through the island: the
   island is loaded whole and the field projected. */
int32_t set_and_read_lo(struct req *p, int32_t lo)
{
    p->status = (word){ .lo = lo, .hi = 4 };
    return p->status.lo;
}

uint32_t set_and_read_hi(struct req *p, uint32_t hi)
{
    p->status = (word){ .hi = hi };
    return p->status.hi;
}
