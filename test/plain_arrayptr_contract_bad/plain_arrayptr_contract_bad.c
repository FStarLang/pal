// A `_plain` pointer into an array has no elements of its own: they are those
// of the array the contract owns at that address, and here it owns one only at
// another pointer.
#include <stddef.h>
#include "pal.h"

struct segment { size_t size; };

#define SEGS(p, xs) array_pts_to Struct_segment.struct_segment_repr (FStar.SizeT.v $(sizeof(struct segment))) (FStar.SizeT.v $(_Alignof(struct segment))) $(p) 0.5R xs

_requires(_inline_pulse(exists* xs. SEGS(other, xs) ** pure (FStar.Seq.length xs > 0)))
_ensures(_inline_pulse(exists* xs. SEGS(other, xs)))
size_t
first_size(_arrayptr _plain struct segment const *segments,
           _arrayptr _plain struct segment const *other)
{
    return segments->size;
}
