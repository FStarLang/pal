/* A literal stored to an array element that a `$unfold-uninit` notes. The
   slot holds an overlay, so the literal is split into per-field stores; they
   initialise the element's storage rather than focus a value it lacks. */
#include "pal.h"
#include <stdint.h>
#include <stddef.h>

union _overlay tagbits { uint64_t bits; uint32_t halves[2]; };
struct slot { uint32_t key; union tagbits tag; };
struct bank { uint32_t count; struct slot slots[4]; };
struct pair { uint32_t a; uint32_t b; };
struct pairs { uint32_t count; struct pair items[4]; };

void publish(_plain struct slot *q)
    _preserves(_inline_pulse(exists* v. struct_slot_pts_to $(q) 1.0R v));

void claim(_plain struct bank *b, size_t i)
    _requires(i < 4)
    _requires(_inline_pulse(struct_slot_pts_to_uninit (Slots.elem $(b) $(i))))
    _ensures(_inline_pulse(exists* v. struct_slot_pts_to (Slots.elem $(b) $(i)) 1.0R v))
{
    _plain struct slot *q;
    q = &b->slots[i];
    _ghost_stmt(Slots.at $(b) $(i));
    _ghost_stmt($unfold-uninit(struct slot) $(q));
    *q = (struct slot){ .key = 1, .tag.bits = 7 };
    publish(q);
    /* `back` takes the slot; without `$released` the `if`'s frame would
       still ask for it at `q`. */
    _ghost_stmt($released(struct slot) $(q));
    _ghost_stmt(Slots.back $(b) $(i));
    _plain size_t j = i;
    if (j > 1)
        _ensures(_inline_pulse(exists* v. struct_slot_pts_to (Slots.elem $(b) $(i)) 1.0R v))
    {
        j = 0;
    }
}

void take(_plain struct pair *q)
    _preserves(_inline_pulse(exists* v. struct_pair_pts_to $(q) 1.0R v));

/* Without an overlay the literal is stored whole. */
void claim_pair(_plain struct pairs *b, size_t i)
    _requires(i < 4)
    _requires(_inline_pulse(struct_pair_pts_to_uninit (Slots.item $(b) $(i))))
    _ensures(_inline_pulse(exists* v. struct_pair_pts_to (Slots.item $(b) $(i)) 1.0R v))
{
    _plain struct pair *q;
    q = &b->items[i];
    _ghost_stmt(Slots.at_item $(b) $(i));
    _ghost_stmt($unfold-uninit(struct pair) $(q));
    *q = (struct pair){ .a = 1, .b = 2 };
    take(q);
    _ghost_stmt(Slots.back_item $(b) $(i));
}
