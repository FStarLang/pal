module Rec_pieces
#lang-pulse
open Pulse
open Pulse.Lib.C.Palow.Ptr
open Pulse.Lib.C.Palow
open Pulse.Lib.C.Palow.Scalar
open Pulse.Lib.C.Palow.CTypes
open Pulse.Lib.C.Palow.Machine
open Struct_rec

(* A record as its producer leaves it: `link` and `status` written, `spare`
   never, the whole hidden behind one predicate. *)
unfold let parts (p: ptr) : slprop =
  struct_rec_padding p 1.0R **
  (exists* (l: ptr). ptr_pts_to (p +! struct_rec_offsetof_link) 1.0R l) **
  (exists* (s: FStar.Int32.t). int32_t_pts_to (p +! struct_rec_offsetof_status) 1.0R s) **
  uint32_t_pts_to_uninit (p +! struct_rec_offsetof_spare)

let pieces (p: ptr) : slprop = parts p

ghost fn open_pieces (p: ptr)
  requires pieces p
  ensures parts p
{
  unfold pieces p
}

ghost fn close_pieces (p: ptr)
  requires parts p
  ensures pieces p
{
  fold pieces p
}
