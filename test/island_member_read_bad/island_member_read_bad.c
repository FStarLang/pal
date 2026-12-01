#include "pal.h"
#include <stdint.h>

typedef union word {
    struct { int32_t lo; uint32_t hi; };
    uint64_t bits;
} word;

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

/* The read loads the island whole, so it needs the island readable, which
   nothing here gives. */
int32_t read_lo(struct req *p)
{
    return p->status.lo;
}
