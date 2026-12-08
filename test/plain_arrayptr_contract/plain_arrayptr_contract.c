// A `_plain` pointer into an array is given its elements by the contract, which
// owns an array at that very address. Annotation order does not matter:
// `_arrayptr _plain` and `_array _plain` mean what `_plain _arrayptr` and
// `_plain _array` do. One the contract owns as a cell, not as an array, is an
// ordinary pointer.
#include <stddef.h>
#include "pal.h"

struct segment { size_t size; };

#define SEGS(p, xs) array_pts_to Struct_segment.struct_segment_repr (FStar.SizeT.v $(sizeof(struct segment))) (FStar.SizeT.v $(_Alignof(struct segment))) $(p) 0.5R xs

_requires(_inline_pulse(exists* xs. SEGS(segments, xs) ** pure (FStar.Seq.length xs > 0)))
_ensures(_inline_pulse(exists* xs. SEGS(segments, xs)))
size_t
first_size(_arrayptr _plain struct segment const *segments)
{
    return segments->size;
}

_requires(_inline_pulse(exists* xs. SEGS(segments, xs) ** pure (FStar.Seq.length xs > 1)))
_ensures(_inline_pulse(exists* xs. SEGS(segments, xs)))
size_t
second_size(_plain _arrayptr struct segment const *segments)
{
    return segments[1].size;
}

_requires(_inline_pulse(exists* xs. SEGS(segments, xs) ** pure (FStar.Seq.length xs > 0)))
_ensures(_inline_pulse(exists* xs. SEGS(segments, xs)))
size_t
first_size_array(_array _plain struct segment const *segments)
{
    return segments->size;
}

_requires(_inline_pulse(ptr_pts_to $(cursor) 1.0R $(base)))
_ensures(_inline_pulse(exists* p. ptr_pts_to $(cursor) 1.0R p))
void
step_cursor(_plain _arrayptr struct segment const **cursor,
            _arrayptr _plain struct segment const *base)
{
    *cursor = base;
}
