#include "pal.h"
#include <stdint.h>

/* The hint makes nothing whole: a body that names every field as written and
   returns without the closing ghost step still owes its postcondition. */

struct params {
    void *cursor;
    uint32_t start;
};

struct outer {
    int32_t *req;
    struct params inner;
};

void forget_close(_plain struct outer *o)
_ghost_arg(int32_t *r)
_ghost_arg(void *c)
_preserves(_inline_pulse(Written_Pieces.kept $(o) $(r) $(c)))
{
    _ghost_stmt(Written_Pieces.open_kept $(o));
    _ghost_stmt($scattered(struct outer) $(o));
    _ghost_stmt($scattered(struct params) $(&o->inner));
    _ghost_stmt($written(struct outer::req) $(o));
    _ghost_stmt($written(struct outer::inner) $(o));
    _ghost_stmt($written(struct params::cursor) $(&o->inner));
    _ghost_stmt($written(struct params::start) $(&o->inner));
}
