#include "pal.h"
#include <stdint.h>
#include <stddef.h>

/* The parameter is retargeted after the `$scattered` hint and then read
   through: the snapshot was of what the caller passed, and the use is
   checked against it, so F* rejects the read rather than let it reach the
   old object's fields under the new pointer. */

struct rec {
	void *link;
	int32_t status;
	uint32_t spare;
};

void *take(_plain struct rec *p, _plain struct rec *o)
_requires(_inline_pulse(Rec_pieces.pieces $(p) ** Rec_pieces.pieces $(o)))
_ensures(_inline_pulse(Rec_pieces.parts $(p) ** Rec_pieces.pieces $(o)))
{
	void *r = NULL;
	_ghost_stmt(Rec_pieces.open_pieces $(p));
	_ghost_stmt($scattered(struct rec) $(p));
	p = o;
	r = p->link;
	return r;
}
