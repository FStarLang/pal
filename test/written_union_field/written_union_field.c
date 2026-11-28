#include "pal.h"
#include <stdint.h>

/* A union-typed field of an object handed over in pieces. `$written` names
   the field: a read of `h->u` goes by address and needs that cell's own
   points-to, and as for any union value, the read needs the author's ghost
   state to give its active member (here `Written_Union.kept`, whose union
   is the `m` arm). */

union num {
    uint32_t m;
    int32_t n;
};

struct holder {
    uint32_t tag;
    union num u;
    uint32_t rest;
};

uint32_t member_m(union num x)
_requires(x.m._active)
_ensures(return == x.m)
{
    return x.m;
}

/* The field read whole, by value, then its member. */
uint32_t read_whole(_plain struct holder *h)
_ghost_arg(uint32_t v)
_preserves(_inline_pulse(Written_Union.kept $(h) $(v)))
_ensures(return == v)
{
    _ghost_stmt(Written_Union.open_kept $(h));
    _ghost_stmt($scattered(struct holder) $(h));
    _ghost_stmt($written(struct holder::u) $(h));
    union num x = h->u;
    _ghost_stmt(Written_Union.close_kept $(h));
    return x.m;
}

/* The field passed whole, by value, to a function that needs its active
   member. */
uint32_t pass_whole(_plain struct holder *h)
_ghost_arg(uint32_t v)
_preserves(_inline_pulse(Written_Union.kept $(h) $(v)))
_ensures(return == v)
{
    _ghost_stmt(Written_Union.open_kept $(h));
    _ghost_stmt($scattered(struct holder) $(h));
    _ghost_stmt($written(struct holder::u) $(h));
    uint32_t r = member_m(h->u);
    _ghost_stmt(Written_Union.close_kept $(h));
    return r;
}
