#include "pal.h"
#include <stdint.h>

/* As native_struct_pieces_array_field, without the bound on the count: an
   array field of a struct in pieces is still subscripted under the array's
   own bounds check, so the store past the end is rejected. */

struct id {
  uint64_t lo;
  uint64_t hi;
};

struct reserve {
  int flags;
  uint8_t count;
  struct id list[5];
};

void append(_plain struct reserve *r, _plain struct id v)
  _requires(_inline_pulse(exists* (c: UInt8.t).
    uint8_t_pts_to $(&r->count) 1.0R c))
  _requires(_inline_pulse(exists* (l: Seq.seq Struct_id.struct_id).
    array_pts_to Struct_id.struct_id_repr 16 (SizeT.v Struct_id.struct_id_alignof)
      ($(r) +! Struct_reserve.struct_reserve_offsetof_list) 1.0R l **
    pure (Seq.length l == 5)))
  _ensures(_inline_pulse(exists* (c: UInt8.t). uint8_t_pts_to $(&r->count) 1.0R c))
  _ensures(_inline_pulse(exists* (l: Seq.seq Struct_id.struct_id).
    array_pts_to Struct_id.struct_id_repr 16 (SizeT.v Struct_id.struct_id_alignof)
      ($(r) +! Struct_reserve.struct_reserve_offsetof_list) 1.0R l **
    pure (Seq.length l == 5)))
{
  r->list[r->count] = v;
  r->count += 1;
}
