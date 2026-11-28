#include "pal.h"
#include <stdint.h>

/* As written_union_field, but the author's ghost state holds the `n` arm.
   `$written` names the field, not a member: reading the field whole still
   needs the active-member proof, so F* rejects the read as the `m` arm. */

union num {
    uint32_t m;
    int32_t n;
};

struct holder {
    uint32_t tag;
    union num u;
    uint32_t rest;
};

uint32_t read_whole_inactive(_plain struct holder *h)
_ghost_arg(int32_t v)
_preserves(_inline_pulse(Written_Union.kept_n $(h) $(v)))
{
    _ghost_stmt(Written_Union.open_kept_n $(h));
    _ghost_stmt($scattered(struct holder) $(h));
    _ghost_stmt($written(struct holder::u) $(h));
    union num x = h->u;
    _ghost_stmt(Written_Union.close_kept_n $(h));
    return x.m;
}
