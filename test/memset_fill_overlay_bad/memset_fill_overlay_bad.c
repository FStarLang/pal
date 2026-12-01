#include "pal.h"
#include <stdint.h>
#include <string.h>

union _overlay slot {
    struct {
        uint32_t tag;
        uint32_t count;
    } hdr;
    uint64_t raw;
};

// A read after the poison fill does not see what the object held before it:
// the object was zero, and reads 0xBBBBBBBBBBBBBBBB now.
uint64_t poison_then_read(_plain union slot *s)
    _requires(_inline_pulse(union_slot_pts_to $(s) 1.0R (zeroed 8)))
    _ensures(_inline_pulse(exists* u. union_slot_pts_to $(s) 1.0R u))
    _ensures(return == 0)
{
    memset(s, 0xBB, sizeof(*s));
    return s->raw;
}
