#include "pal.h"
#include <stdint.h>

/* An object a contract hands over in pieces behind a predicate, every field
   with a value. `x->f += e` and `x->f++` read the field and replace its
   value, so the write goes through the field's points-to with a value, where
   a plain store into scattered storage needs it uninitialized (the author's
   ghost step forgets the stamp before its plain store). The owner is never
   written, so the object stays in pieces. The controls:
   `scattered_rmw_uninit_bad` (the field holds no value to read) and
   `scattered_rmw_then_write_bad` (a plain store in a later statement still
   needs the storage). */

struct counter {
	uint64_t total;
	uint32_t count;
	uint64_t stamp;
	void *owner;
};

void tally(_plain struct counter *c, uint64_t add, uint64_t now)
_requires(_inline_pulse(Counter_pieces.pieces $(c)))
_ensures(_inline_pulse(Counter_pieces.pieces $(c)))
{
	_ghost_stmt(Counter_pieces.open_pieces $(c));
	_ghost_stmt(Counter_pieces.clear_stamp $(c));
	_ghost_stmt($scattered(struct counter) $(c));
	c->stamp = now;
	c->total += add;
	c->count++;
	c->total += c->stamp / 2;
	_ghost_stmt($released(struct counter) $(c));
	_ghost_stmt(Counter_pieces.close_pieces $(c));
}
