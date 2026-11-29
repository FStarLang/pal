#include "pal.h"
#include <stddef.h>

/* The control for `scattered_array_field_uninit`: an element of the array
   field is read before anything writes it. Through the `maybe` view the
   element is only storage, so the read has no value to return and F*
   rejects the body. */

struct elem {
	unsigned int lo;
	unsigned int hi;
};

struct ctx {
	unsigned int n;
	struct elem ids[4];
};

struct elem fill_bad(_plain struct ctx *c, struct elem v)
_requires(_inline_pulse(uint32_t_pts_to_uninit ($(c) +! struct_ctx_offsetof_n) **
	array_pts_to_uninit struct_elem_repr 8 (SizeT.v struct_elem_alignof) 4 ($(c) +! struct_ctx_offsetof_ids) **
	struct_ctx_padding $(c) 1.0R))
_ensures(_inline_pulse(exists* (xs: Seq.seq (option struct_elem)).
	uint32_t_pts_to_uninit ($(c) +! struct_ctx_offsetof_n) **
	array_pts_to (maybe_repr struct_elem_repr 8) 8 (SizeT.v struct_elem_alignof) ($(c) +! struct_ctx_offsetof_ids) 1.0R xs **
	struct_ctx_padding $(c) 1.0R))
{
	struct elem r;
	_ghost_stmt(unfold (array_pts_to_uninit struct_elem_repr 8 (SizeT.v struct_elem_alignof) 4
		($(c) +! struct_ctx_offsetof_ids)));
	_ghost_stmt($scattered(struct ctx) $(c));
	c->ids[0] = v;
	r = c->ids[1];
	return r;
}
