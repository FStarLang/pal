module Written_Pieces
#lang-pulse
open Pulse
open Pulse.Lib.C.Palow.Ptr
open Pulse.Lib.C.Palow
open Pulse.Lib.C.Palow.Scalar
open Pulse.Lib.C.Palow.CTypes
open Struct_outer
open Struct_params

(* The object in pieces, behind a name the translator cannot see through
   (as a handler's spec is): `req` and `inner.cursor` hold values,
   `inner.start` was never written. *)
let kept (o: ptr) (r c: ptr) : slprop =
  struct_outer_padding o 1.0R **
  ptr_pts_to (o +! struct_outer_offsetof_req) 1.0R r **
  struct_params_padding (o +! struct_outer_offsetof_inner) 1.0R **
  ptr_pts_to ((o +! struct_outer_offsetof_inner) +! struct_params_offsetof_cursor) 1.0R c **
  uint32_t_pts_to_uninit ((o +! struct_outer_offsetof_inner) +! struct_params_offsetof_start)

ghost fn open_kept (o: ptr) (#r #c: ptr)
  requires kept o r c
  ensures struct_outer_padding o 1.0R **
    ptr_pts_to (o +! struct_outer_offsetof_req) 1.0R r **
    struct_params_padding (o +! struct_outer_offsetof_inner) 1.0R **
    ptr_pts_to ((o +! struct_outer_offsetof_inner) +! struct_params_offsetof_cursor) 1.0R c **
    uint32_t_pts_to_uninit ((o +! struct_outer_offsetof_inner) +! struct_params_offsetof_start)
{
  unfold kept o r c
}

ghost fn close_kept (o: ptr) (#r #c: ptr)
  requires struct_outer_padding o 1.0R **
    ptr_pts_to (o +! struct_outer_offsetof_req) 1.0R r **
    struct_params_padding (o +! struct_outer_offsetof_inner) 1.0R **
    ptr_pts_to ((o +! struct_outer_offsetof_inner) +! struct_params_offsetof_cursor) 1.0R c **
    uint32_t_pts_to_uninit ((o +! struct_outer_offsetof_inner) +! struct_params_offsetof_start)
  ensures kept o r c
{
  fold kept o r c
}
