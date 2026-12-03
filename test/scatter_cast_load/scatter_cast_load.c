#include "pal.h"
#include <stdint.h>
#include <stddef.h>

/* A pointer local loaded once from an untyped context field under a cast
   to a pointer typedef, `p = (PREC)m->ctx;`, which a `$scattered` hint
   further on names: the hint takes a snapshot of the loaded pointer, as for
   a load without a cast, and the reads go by address. `spare` was never
   written, so focusing the whole record would fail.
   `scatter_cast_load_retype_bad` is the control. */

struct rec {
	void *link;
	int32_t status;
	uint32_t spare;
};

typedef struct rec *PREC;

struct msg {
	void *ctx;
	int32_t code;
};

int32_t done(_plain struct msg *m)
_requires(_inline_pulse(exists* (mv: struct_msg).
	struct_msg_pts_to $(m) 1.0R mv ** Rec_pieces.pieces mv.fld_ctx))
_ensures(_inline_pulse(exists* (mv: struct_msg).
	struct_msg_pts_to $(m) 1.0R mv ** Rec_pieces.pieces mv.fld_ctx))
{
	PREC p;
	int32_t s;
	p = (PREC)m->ctx;
	_ghost_stmt(Rec_pieces.open_pieces $(p));
	_ghost_stmt($scattered(struct rec) $(p));
	s = p->status;
	_ghost_stmt(Rec_pieces.close_pieces $(p));
	return s;
}
