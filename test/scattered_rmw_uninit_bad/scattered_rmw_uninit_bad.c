#include "pal.h"
#include <stdint.h>

/* The control for `scattered_rmw`: the total holds no value, so `+=` has
   nothing to read. */

struct counter {
	uint64_t total;
	uint32_t count;
	uint64_t stamp;
	void *owner;
};

void tally(_plain struct counter *c, uint64_t add)
_requires(_inline_pulse(Counter_pieces.pieces $(c)))
_ensures(_inline_pulse(Counter_pieces.filled_pieces $(c)))
{
	_ghost_stmt(Counter_pieces.open_pieces $(c));
	_ghost_stmt($scattered(struct counter) $(c));
	c->total += add;
	_ghost_stmt($released(struct counter) $(c));
	_ghost_stmt(Counter_pieces.close_filled $(c));
}
