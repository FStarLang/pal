#include "pal.h"
#include <stdint.h>

/* `read_then_fill` (test/written_read) without its closing ghost steps. The
   hints name `req`, `inner` and `inner.cursor`; the body writes only
   `inner.start`. Hinted fields are the author's and never count towards
   gathering, so nothing gathers `inner` or the object, and the whole-object
   postcondition is not met. */

struct params {
    void *cursor;
    uint32_t start;
};

struct outer {
    int32_t *req;
    struct params inner;
};

uint32_t read_then_fill(_plain struct outer *o)
_ghost_arg(int32_t *r)
_ghost_arg(void *c)
_requires(_inline_pulse(Written_Pieces.kept $(o) $(r) $(c)))
_ensures(_inline_pulse(exists* v. Struct_outer.struct_outer_pts_to $(o) 1.0R v))
{
    _ghost_stmt(Written_Pieces.open_kept $(o));
    _ghost_stmt($scattered(struct outer) $(o));
    _ghost_stmt($scattered(struct params) $(&o->inner));
    _ghost_stmt($written(struct outer::req) $(o));
    _ghost_stmt($written(struct outer::inner) $(o));
    _ghost_stmt($written(struct params::cursor) $(&o->inner));
    int32_t *p = o->req;
    void *q = o->inner.cursor;
    o->inner.start = 7;
    return 7;
}
