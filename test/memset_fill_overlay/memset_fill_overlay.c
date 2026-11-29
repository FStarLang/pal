#include "pal.h"
#include <stdint.h>
#include <string.h>

struct cell {
    uint32_t v;
};

// An overlay union's value is its bytes, so a whole-object fill with any
// constant leaves exactly those bytes -- here over a pointer member too,
// which the bytes need not encode.
union _overlay slot {
    struct {
        struct cell *owner;
        uint32_t tag;
        uint32_t count;
    } hdr;
    uint64_t raw[2];
};

// Takes the storage back, whatever it holds.
void release(_plain union slot *s)
    _requires(_inline_pulse(exists* u. union_slot_pts_to $(s) 1.0R u));

// A debug poison fill: the bytes are known exactly afterwards.
void poison(_plain union slot *s)
    _requires(_inline_pulse(exists* u. union_slot_pts_to $(s) 1.0R u))
    _ensures(_inline_pulse(union_slot_pts_to $(s) 1.0R (filled 16 0xBBuy)))
{
    memset(s, 0xBB, sizeof(*s));
}

// Poison before release, the pattern the fill exists for.
void poison_and_release(_plain union slot *s)
    _requires(_inline_pulse(exists* u. union_slot_pts_to $(s) 1.0R u))
{
    memset(s, 0xAA, sizeof(union slot));
    release(s);
}
