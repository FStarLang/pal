#include "pal.h"
#include <stdint.h>

/* The control for `scattered_rmw`: only a store in the statement that read
   the field replaces its value. A plain store in a later statement still
   fills storage, which the context does not have. */

struct counter {
	uint64_t total;
	uint32_t count;
	uint64_t stamp;
	void *owner;
};

void tally(_plain struct counter *c, uint64_t add)
_requires(_inline_pulse(Counter_pieces.pieces $(c)))
_ensures(_inline_pulse(Counter_pieces.pieces $(c)))
{
	_ghost_stmt(Counter_pieces.open_pieces $(c));
	_ghost_stmt($scattered(struct counter) $(c));
	c->total += add;
	c->total = add;
	_ghost_stmt($released(struct counter) $(c));
	_ghost_stmt(Counter_pieces.close_pieces $(c));
}
