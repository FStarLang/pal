module AtCall

(* A predicate that takes the points-to of `q` away, as a lending weaken does:
   once `lend` has run, `*q` can no longer be read. A call that needs `owes`
   and reads `*q` for an argument needs `lend` between the two. *)

open Pulse.Lib.Pervasives
open Pulse.Lib.C.Palow.Ptr
open Pulse.Lib.C.Palow.CTypes
module Int32 = FStar.Int32

#lang-pulse

unfold let plain_pts_to (q: ptr) (v: Int32.t) : slprop = int32_t_pts_to q 1.0R v

let owes (q: ptr) (v: Int32.t) : slprop = int32_t_pts_to q 1.0R v

ghost fn lend (q: ptr) (v: Int32.t)
  requires int32_t_pts_to q 1.0R v
  ensures owes q v
{
  fold (owes q v)
}

ghost fn settle (q: ptr) (v: Int32.t)
  requires owes q v
  ensures int32_t_pts_to q 1.0R v
{
  unfold (owes q v)
}

(* The same, at a value only provably equal to the one `q` holds. *)
ghost fn lend_at (q: ptr) (v w: Int32.t)
  requires int32_t_pts_to q 1.0R v ** pure (w == v)
  ensures owes q w
{
  rewrite (int32_t_pts_to q 1.0R v) as (int32_t_pts_to q 1.0R w);
  fold (owes q w)
}

ghost fn settle_at (q: ptr) (w v: Int32.t)
  requires owes q w ** pure (w == v)
  ensures int32_t_pts_to q 1.0R v
{
  unfold (owes q w);
  rewrite (int32_t_pts_to q 1.0R w) as (int32_t_pts_to q 1.0R v)
}
