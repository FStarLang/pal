#include "pal.h"
#include <stddef.h>

/* An array field of an object the author has `$scattered`: the storage is
   uninitialised, so each element is written through the array's `maybe`
   view, and only the elements written hold values -- one of which is read
   back. The contract holds
   the object in its fields' uninitialised storage. */

struct elem {
	unsigned int lo;
	unsigned int hi;
};

struct ctx {
	unsigned int n;
	struct elem ids[4];
};

struct elem fill(_plain struct ctx *c, struct elem v)
_requires(_inline_pulse(uint32_t_pts_to_uninit ($(c) +! struct_ctx_offsetof_n) **
	array_pts_to_uninit struct_elem_repr 8 (SizeT.v struct_elem_alignof) 4 ($(c) +! struct_ctx_offsetof_ids) **
	struct_ctx_padding $(c) 1.0R))
_ensures(_inline_pulse(pure ($(return) == $(v)) ** exists* (xs: Seq.seq (option struct_elem)).
	uint32_t_pts_to_uninit ($(c) +! struct_ctx_offsetof_n) **
	array_pts_to (maybe_repr struct_elem_repr 8) 8 (SizeT.v struct_elem_alignof) ($(c) +! struct_ctx_offsetof_ids) 1.0R xs **
	struct_ctx_padding $(c) 1.0R **
	pure (Seq.length xs == 4 /\ Seq.index xs 0 == Some $(v) /\ Seq.index xs 1 == Some $(v))))
{
	struct elem r;
	_ghost_stmt(unfold (array_pts_to_uninit struct_elem_repr 8 (SizeT.v struct_elem_alignof) 4
		($(c) +! struct_ctx_offsetof_ids)));
	_ghost_stmt($scattered(struct ctx) $(c));
	c->ids[0] = v;
	c->ids[1] = v;
	r = c->ids[0];
	return r;
}

/* The same through a pointer local loaded once, which names the same
   storage at every use. */
struct elem fill_loaded(_plain struct ctx **slot, struct elem v)
_requires(_inline_pulse(exists* (c: ptr). ptr_pts_to $(slot) 1.0R c **
	array_pts_to_uninit struct_elem_repr 8 (SizeT.v struct_elem_alignof) 4 (c +! struct_ctx_offsetof_ids)))
_ensures(_inline_pulse(pure ($(return) == $(v)) ** exists* (c: ptr) (xs: Seq.seq (option struct_elem)).
	ptr_pts_to $(slot) 1.0R c **
	array_pts_to (maybe_repr struct_elem_repr 8) 8 (SizeT.v struct_elem_alignof) (c +! struct_ctx_offsetof_ids) 1.0R xs **
	pure (Seq.length xs == 4 /\ Seq.index xs 0 == Some $(v))))
{
	struct elem r;
	struct ctx *q = *slot;
	_ghost_stmt(unfold (array_pts_to_uninit struct_elem_repr 8 (SizeT.v struct_elem_alignof) 4
		($(q) +! struct_ctx_offsetof_ids)));
	_ghost_stmt($scattered(struct ctx) $(q));
	q->ids[0] = v;
	r = q->ids[0];
	return r;
}
