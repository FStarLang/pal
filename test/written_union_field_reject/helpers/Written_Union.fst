module Written_Union
#lang-pulse
open Pulse
open Pulse.Lib.C.Palow.Ptr
open Pulse.Lib.C.Palow
open Pulse.Lib.C.Palow.Scalar
open Pulse.Lib.C.Palow.CTypes
open Struct_holder
open Union_num

(* The object in pieces, behind a name the translator cannot see through:
   `u` holds a value whose active member is `n`, not `m`; `tag` and `rest`
   were never written. *)
let kept_n (h: ptr) (v: Int32.t) : slprop =
  struct_holder_padding h 1.0R **
  uint32_t_pts_to_uninit (h +! struct_holder_offsetof_tag) **
  union_num_pts_to (h +! struct_holder_offsetof_u) 1.0R (Union_num_n v) **
  uint32_t_pts_to_uninit (h +! struct_holder_offsetof_rest)

ghost fn open_kept_n (h: ptr) (#v: Int32.t)
  requires kept_n h v
  ensures struct_holder_padding h 1.0R **
    uint32_t_pts_to_uninit (h +! struct_holder_offsetof_tag) **
    union_num_pts_to (h +! struct_holder_offsetof_u) 1.0R (Union_num_n v) **
    uint32_t_pts_to_uninit (h +! struct_holder_offsetof_rest)
{
  unfold kept_n h v
}

ghost fn close_kept_n (h: ptr) (#v: Int32.t)
  requires struct_holder_padding h 1.0R **
    uint32_t_pts_to_uninit (h +! struct_holder_offsetof_tag) **
    union_num_pts_to (h +! struct_holder_offsetof_u) 1.0R (Union_num_n v) **
    uint32_t_pts_to_uninit (h +! struct_holder_offsetof_rest)
  ensures kept_n h v
{
  fold kept_n h v
}
