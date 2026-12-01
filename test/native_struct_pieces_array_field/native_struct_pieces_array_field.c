#include "pal.h"
#include <stdint.h>

/* A struct held in pieces: the contract owns the count and the array field
   at their own addresses, never the whole `reserve`. A subscript of the
   array field is an access at the field's address, with no focus of the
   struct, just as the count's accesses are. */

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
    uint8_t_pts_to $(&r->count) 1.0R c ** pure (UInt8.v c < 5)))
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

struct id first(_plain struct reserve *r)
  _preserves(_inline_pulse(exists* (l: Seq.seq Struct_id.struct_id).
    array_pts_to Struct_id.struct_id_repr 16 (SizeT.v Struct_id.struct_id_alignof)
      ($(r) +! Struct_reserve.struct_reserve_offsetof_list) 0.5R l **
    pure (Seq.length l == 5)))
{
  return r->list[0];
}
