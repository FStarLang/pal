/* The storage granted is slot `i`, but the literal is stored to slot `i + 1`:
   noting it as storage must not let the per-field stores initialise it. */
#include "pal.h"
#include <stdint.h>
#include <stddef.h>

union _overlay tagbits { uint64_t bits; uint32_t halves[2]; };
struct slot { uint32_t key; union tagbits tag; };
struct bank { uint32_t count; struct slot slots[4]; };

void publish(_plain struct slot *q)
    _preserves(_inline_pulse(exists* v. struct_slot_pts_to $(q) 1.0R v));

void claim(_plain struct bank *b, size_t i)
    _requires(i < 3)
    _requires(_inline_pulse(struct_slot_pts_to_uninit (Slots.elem $(b) $(i))))
{
    _plain struct slot *q;
    q = &b->slots[i + 1];
    _ghost_stmt(Slots.at $(b) $(i));
    _ghost_stmt($unfold-uninit(struct slot) $(q));
    *q = (struct slot){ .key = 1, .tag.bits = 7 };
    publish(q);
}
