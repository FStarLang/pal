#include "pal.h"
#include <stdint.h>
#include <stddef.h>

/* The cast names a different pointee type than the pieces the context
   holds. The snapshot is only of the pointer: the hint's type picks the
   fields' offsets, and the read of `other.b` needs that field's points-to,
   which nothing holds -- the pieces are a `rec`'s. */

struct rec {
	void *link;
	int32_t status;
	uint32_t spare;
};

struct other {
	int32_t a;
	int32_t b;
	void *c;
};

struct msg {
	void *ctx;
	int32_t code;
};

int32_t done(_plain struct msg *m)
_requires(_inline_pulse(exists* (mv: struct_msg).
	struct_msg_pts_to $(m) 1.0R mv ** Rec_pieces.pieces mv.fld_ctx))
_ensures(_inline_pulse(emp))
{
	struct other *o;
	int32_t s;
	o = (struct other *)m->ctx;
	_ghost_stmt(Rec_pieces.open_pieces $(o));
	_ghost_stmt($scattered(struct other) $(o));
	s = o->b;
	return s;
}
