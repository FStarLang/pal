module Counter_pieces
#lang-pulse
open Pulse
open Pulse.Lib.C.Palow.Ptr
open Pulse.Lib.C.Palow
open Pulse.Lib.C.Palow.Scalar
open Pulse.Lib.C.Palow.CTypes
open Pulse.Lib.C.Palow.Machine
open Struct_counter

(* A counter as a gate lends it: its fields one points-to each, behind one
   predicate. *)
unfold let parts (c: ptr) : slprop =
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

ghost fn close_pieces (c: ptr)
  requires parts c
  ensures pieces c
{
  fold pieces c
}

(* The stamp is written next. *)
ghost fn clear_stamp (c: ptr) (#s: FStar.UInt64.t)
  requires uint64_t_pts_to (c +! struct_counter_offsetof_stamp) 1.0R s
  ensures uint64_t_pts_to_uninit (c +! struct_counter_offsetof_stamp)
{
  uint64_t_forget (c +! struct_counter_offsetof_stamp)
}
