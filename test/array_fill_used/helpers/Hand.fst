module Hand

#lang-pulse
open Pulse
open Pulse.Lib.C.Palow
open Pulse.Lib.C.Palow.Ptr
open Pulse.Lib.C.Palow.CTypes
open Pulse.Lib.C.Palow.Array
open ArrayFill
module T = FStar.Tactics.V2

fn read4 (a: ptr) (#p: perm) (#xs: erased (xs: Seq.seq Int8.t { Seq.length xs == 4 }))
  preserves array_pts_to int8_t_repr 1 (SizeT.v int8_t_alignof) a p xs
  returns  r : (s: Seq.seq Int8.t { Seq.length s == 4 })
  ensures  pure (r == reveal xs)
{
  array_int8_t_1_4_read a
}

(* Nothing fills `"a"`'s `char[2]`, and `fill_local` calls only `_from`. *)
let absent (n: string) : T.Tac unit =
  T.guard (None? (T.lookup_typ (T.top_env ()) ["ArrayFill"; n]))

let _ = assert True by (absent "array_int8_t_1_2_from"; absent "array_int8_t_1_3_fill")
