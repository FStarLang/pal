#include "pal.h"
#include <stdint.h>

/* An array field of storage being filled one field at a time, written
   element by element. The struct is not a value until every field is
   written, so the elements are written at the field's own address through
   the array's `maybe` view rather than by focusing the struct; the write
   that fills the last element makes the field values, and since it is the
   last field the object is gathered back into a value. */

struct drs {
	uint64_t Value;
};

struct range {
	uint64_t Start;
	struct drs RunStart;
	uint32_t Count;
	uint32_t Reserved[3];
};

struct media {
	uint64_t Start;
	uint64_t RunStart;
	uint32_t Count;
	uint32_t Reserved[3];
};

/* An `_out` parameter. */
void range_read(const struct media *m, _out struct range *o)
_ensures(o->Start == m->Start && o->RunStart.Value == m->RunStart &&
	 o->Count == m->Count && o->Reserved[0] == m->Reserved[0] &&
	 o->Reserved[1] == m->Reserved[1] && o->Reserved[2] == m->Reserved[2])
{
	o->Start = m->Start;
	o->RunStart.Value = m->RunStart;
	o->Count = m->Count;
	o->Reserved[0] = m->Reserved[0];
	o->Reserved[1] = m->Reserved[1];
	o->Reserved[2] = m->Reserved[2];
}

/* The array field first, out of order, then the scalars: the object is
   gathered by whichever write completes it. */
void range_fill_first(_out struct range *o, uint32_t v)
_ensures(o->Count == 7 && o->Reserved[1] == v)
{
	o->Reserved[2] = 0;
	o->Reserved[0] = v;
	o->Start = 1;
	o->Reserved[1] = v;
	o->RunStart.Value = 2;
	o->Count = 7;
}

/* A local, read back once it is whole. */
uint32_t range_local(uint32_t v)
_ensures(return == v)
{
	struct range r;
	r.Reserved[0] = 1;
	r.Start = 2;
	r.RunStart.Value = 3;
	r.Count = 4;
	r.Reserved[1] = v;
	r.Reserved[2] = 5;
	return r.Reserved[1];
}

/* An object the author `$scattered`, with the array field unfolded to its
   `maybe` view and gathered by the author's own ghost step. */
void range_scattered(const struct media *m, _plain struct range *o)
_requires(_inline_pulse(uint64_t_pts_to_uninit ($(o) +! struct_range_offsetof_Start) **
	struct_drs_pts_to_uninit ($(o) +! struct_range_offsetof_RunStart) **
	uint32_t_pts_to_uninit ($(o) +! struct_range_offsetof_Count) **
	array_pts_to_uninit uint32_t_repr 4 (SizeT.v uint32_t_alignof) 3 ($(o) +! struct_range_offsetof_Reserved) **
	struct_range_padding $(o) 1.0R))
_ensures(_inline_pulse(exists* (v: struct_range).
	struct_range_pts_to $(o) 1.0R v **
	pure (v.fld_Count == $(m->Count) /\ Seq.index v.fld_Reserved 2 == $(m->Reserved[2]))))
{
	_ghost_stmt(unfold (array_pts_to_uninit uint32_t_repr 4 (SizeT.v uint32_t_alignof) 3
		($(o) +! struct_range_offsetof_Reserved)));
	_ghost_stmt($scattered(struct range) $(o));
	o->Start = m->Start;
	o->RunStart.Value = m->RunStart;
	o->Count = m->Count;
	o->Reserved[0] = m->Reserved[0];
	o->Reserved[1] = m->Reserved[1];
	o->Reserved[2] = m->Reserved[2];
	_ghost_stmt(array_somes uint32_t_repr ($(o) +! struct_range_offsetof_Reserved) 4sz uint32_t_alignof;
		struct_range_gather $(o));
}
