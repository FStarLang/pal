#include "pal.h"
#include <stdint.h>

/* As written_union_field, with the `m` arm active, but the body reads the
   member `h->u.m`. `$written` names the field `u` as a value; it gives no
   points-to for a member of it. The member read is not lowered by address,
   so it still needs the whole object, which is in pieces: F* rejects it. */

union num {
    uint32_t m;
    int32_t n;
};

struct holder {
    uint32_t tag;
    union num u;
    uint32_t rest;
};

uint32_t read_member(_plain struct holder *h)
_ghost_arg(uint32_t v)
_preserves(_inline_pulse(Written_Union.kept $(h) $(v)))
{
    _ghost_stmt(Written_Union.open_kept $(h));
    _ghost_stmt($scattered(struct holder) $(h));
    _ghost_stmt($written(struct holder::u) $(h));
    uint32_t r = h->u.m;
    _ghost_stmt(Written_Union.close_kept $(h));
    return r;
}
