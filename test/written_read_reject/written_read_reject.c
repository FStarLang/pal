#include "pal.h"
#include <stdint.h>

/* The hint wrongly says the never-written `inner.start` holds a value. It only
   changes how the read is lowered: the read by address needs the cell's own
   points-to, which the ghost state does not have, so F* rejects the read at
   that cell. */

struct params {
    void *cursor;
    uint32_t start;
};

struct outer {
    int32_t *req;
    struct params inner;
};

uint32_t read_start(_plain struct outer *o)
_ghost_arg(int32_t *r)
_ghost_arg(void *c)
_preserves(_inline_pulse(Written_Pieces.kept $(o) $(r) $(c)))
{
    _ghost_stmt(Written_Pieces.open_kept $(o));
    _ghost_stmt($scattered(struct outer) $(o));
    _ghost_stmt($scattered(struct params) $(&o->inner));
    _ghost_stmt($written(struct outer::inner) $(o));
    _ghost_stmt($written(struct params::start) $(&o->inner));
    uint32_t p = o->inner.start;
    _ghost_stmt(Written_Pieces.close_kept $(o));
    return p;
}
