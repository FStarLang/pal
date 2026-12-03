module Counter_pieces
#lang-pulse
open Pulse
open Pulse.Lib.C.Palow.Ptr
open Pulse.Lib.C.Palow
open Pulse.Lib.C.Palow.Scalar
open Pulse.Lib.C.Palow.CTypes
open Pulse.Lib.C.Palow.Machine
open Struct_counter

(* A counter whose total was never written, behind one predicate. *)
unfold let parts (c: ptr) : slprop =
  struct_counter_padding c 1.0R **
  uint64_t_pts_to_uninit (c +! struct_counter_offsetof_total) **
  (exists* (n: FStar.UInt32.t). uint32_t_pts_to (c +! struct_counter_offsetof_count) 1.0R n) **
  (exists* (s: FStar.UInt64.t). uint64_t_pts_to (c +! struct_counter_offsetof_stamp) 1.0R s) **
  (exists* (o: ptr). ptr_pts_to (c +! struct_counter_offsetof_owner) 1.0R o)

unfold let filled (c: ptr) : slprop =
  struct_counter_padding c 1.0R **
  (exists* (t: FStar.UInt64.t). uint64_t_pts_to (c +! struct_counter_offsetof_total) 1.0R t) **
  (exists* (n: FStar.UInt32.t). uint32_t_pts_to (c +! struct_counter_offsetof_count) 1.0R n) **
  (exists* (s: FStar.UInt64.t). uint64_t_pts_to (c +! struct_counter_offsetof_stamp) 1.0R s) **
  (exists* (o: ptr). ptr_pts_to (c +! struct_counter_offsetof_owner) 1.0R o)

let pieces (c: ptr) : slprop = parts c

ghost fn open_pieces (c: ptr)
  requires pieces c
  ensures parts c
{
  unfold pieces c
}

let filled_pieces (c: ptr) : slprop = filled c

ghost fn close_filled (c: ptr)
  requires filled c
  ensures filled_pieces c
{
  fold filled_pieces c
}
