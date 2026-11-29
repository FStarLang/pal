/* `$released` only stops the emitter carrying the element: the value is
   still in the context, and nothing here hands it on. */
#include "pal.h"
#include <stdint.h>
#include <stddef.h>

union _overlay tagbits { uint64_t bits; uint32_t halves[2]; };
struct slot { uint32_t key; union tagbits tag; };
struct bank { uint32_t count; struct slot slots[4]; };

void claim(_plain struct bank *b, size_t i)
    _requires(i < 4)
    _requires(_inline_pulse(struct_slot_pts_to_uninit (Slots.elem $(b) $(i))))
{
    _plain struct slot *q;
    q = &b->slots[i];
    _ghost_stmt(Slots.at $(b) $(i));
    _ghost_stmt($unfold-uninit(struct slot) $(q));
    *q = (struct slot){ .key = 1, .tag.bits = 7 };
    _ghost_stmt($released(struct slot) $(q));
}
