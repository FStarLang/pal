#include "pal.h"
#include <stdint.h>
#include <stddef.h>

/* A pointer parameter the body clears once it is done with it, so the
   parameter is a local of its own. Up to the `$scattered` hint nothing has
   assigned it, so the hint takes a snapshot of what the caller passed and
   the reads go by address to the fields' own points-to -- `spare` was never
   written, so focusing the whole record would fail. The parameter's type is
   a pointer typedef. Every use is checked against the snapshot.
   `scatter_param_rebound_use_bad` is the control. */

struct rec {
	void *link;
	int32_t status;
	uint32_t spare;
};

typedef struct rec *PREC;

void *take(_plain PREC p)
_requires(_inline_pulse(Rec_pieces.pieces $(p)))
_ensures(_inline_pulse(Rec_pieces.pieces $(p)))
{
	void *r = NULL;
	_ghost_stmt(Rec_pieces.open_pieces $(p));
	_ghost_stmt($scattered(struct rec) $(p));
	if (p->status == 0)
		r = p->link;
	_ghost_stmt(Rec_pieces.close_pieces $(p));
	p = NULL;
	return r;
}
