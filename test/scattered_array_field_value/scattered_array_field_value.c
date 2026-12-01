#include "pal.h"
#include <stddef.h>

/* An array field of a `$scattered` object that the contract holds as values
   is read at its value view: only storage the contract or a ghost step holds
   uninitialised is at the `maybe` view. */

struct ctx {
	unsigned int n;
	unsigned int ids[4];
};

unsigned int get(_plain struct ctx *c)
_requires(_inline_pulse(exists* (xs: Seq.seq UInt32.t).
	uint32_t_pts_to_uninit ($(c) +! struct_ctx_offsetof_n) **
	array_pts_to uint32_t_repr 4 4 ($(c) +! struct_ctx_offsetof_ids) 1.0R xs **
	pure (Seq.length xs == 4 /\ Seq.index xs 2 == 7ul)))
_ensures(_inline_pulse(pure ($(return) == 7ul) ** exists* (xs: Seq.seq UInt32.t).
	uint32_t_pts_to_uninit ($(c) +! struct_ctx_offsetof_n) **
	array_pts_to uint32_t_repr 4 4 ($(c) +! struct_ctx_offsetof_ids) 1.0R xs))
{
	_ghost_stmt($scattered(struct ctx) $(c));
	return c->ids[2];
}
