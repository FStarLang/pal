#include "pal.h"
#include <stdint.h>

/* An object handed over in pieces behind a name (Written_Pieces.kept): `req`
   and `inner.cursor` hold values, `inner.start` was never written. The author
   opens the name, says the object is in pieces (`$scattered`) and which
   pieces hold values (`$written`); the reads of those fields then go by
   address, each needing only its own cell. */

struct params {
    void *cursor;
    uint32_t start;
};

struct outer {
    int32_t *req;
    struct params inner;
};

int32_t *read_req(_plain struct outer *o)
_ghost_arg(int32_t *r)
_ghost_arg(void *c)
_preserves(_inline_pulse(Written_Pieces.kept $(o) $(r) $(c)))
_ensures(_inline_pulse(pure ($(return) == $(r))))
{
    _ghost_stmt(Written_Pieces.open_kept $(o));
    _ghost_stmt($scattered(struct outer) $(o));
    _ghost_stmt($written(struct outer::req) $(o));
    int32_t *p = o->req;
    _ghost_stmt(Written_Pieces.close_kept $(o));
    return p;
}

/* One level down: `inner` is itself in pieces, and only `cursor` holds a
   value. */
void *read_cursor(_plain struct outer *o)
_ghost_arg(int32_t *r)
_ghost_arg(void *c)
_preserves(_inline_pulse(Written_Pieces.kept $(o) $(r) $(c)))
_ensures(_inline_pulse(pure ($(return) == $(c))))
{
    _ghost_stmt(Written_Pieces.open_kept $(o));
    _ghost_stmt($scattered(struct outer) $(o));
    _ghost_stmt($scattered(struct params) $(&o->inner));
    _ghost_stmt($written(struct outer::inner) $(o));
    _ghost_stmt($written(struct params::cursor) $(&o->inner));
    void *p = o->inner.cursor;
    _ghost_stmt(Written_Pieces.close_kept $(o));
    return p;
}

/* Both reads, then the never-written field is filled by an ordinary write.
   That does not complete `inner` or the object: `cursor` and `req` are the
   author's, not the body's, so the author's own ghost steps put the object
   back together, and `$gathered` says so. */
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
    _ghost_stmt(Struct_params.struct_params_gather ($(o) +! Struct_outer.struct_outer_offsetof_inner));
    _ghost_stmt($gathered(struct params) $(&o->inner));
    _ghost_stmt(Struct_outer.struct_outer_gather $(o));
    _ghost_stmt($gathered(struct outer) $(o));
    return 7;
}
