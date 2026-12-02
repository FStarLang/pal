module Slots
#lang-pulse
open Pulse
open Pulse.Lib.C.Palow
open Pulse.Lib.C.Palow.Ptr
open Pulse.Lib.C.Palow.Scalar
open Pulse.Lib.C.Palow.CTypes
open Struct_slot
open Struct_bank
open Struct_pair
open Struct_pairs

(* The address of slot `i` of a bank. *)
let elem (b: ptr) (i: SizeT.t) : ptr =
  if SizeT.v i < 4 then (b +! struct_bank_offsetof_slots) +! (16sz `SizeT.mul` i) else b

ghost fn at (b: ptr) (i: SizeT.t{SizeT.v i < 4})
  requires struct_slot_pts_to_uninit (elem b i)
  ensures  struct_slot_pts_to_uninit ((b +! struct_bank_offsetof_slots) +! (16sz `SizeT.mul` i))
{
  rewrite each elem b i as ((b +! struct_bank_offsetof_slots) +! (16sz `SizeT.mul` i));
}

ghost fn back (b: ptr) (i: SizeT.t{SizeT.v i < 4})
  requires exists* v. struct_slot_pts_to ((b +! struct_bank_offsetof_slots) +! (16sz `SizeT.mul` i)) 1.0R v
  ensures  exists* v. struct_slot_pts_to (elem b i) 1.0R v
{
  rewrite each ((b +! struct_bank_offsetof_slots) +! (16sz `SizeT.mul` i)) as elem b i;
}

(* The address of item `i` of a `struct pairs`. *)
let item (b: ptr) (i: SizeT.t) : ptr =
  if SizeT.v i < 4 then (b +! struct_pairs_offsetof_items) +! (8sz `SizeT.mul` i) else b

ghost fn at_item (b: ptr) (i: SizeT.t{SizeT.v i < 4})
  requires struct_pair_pts_to_uninit (item b i)
  ensures  struct_pair_pts_to_uninit ((b +! struct_pairs_offsetof_items) +! (8sz `SizeT.mul` i))
{
  rewrite each item b i as ((b +! struct_pairs_offsetof_items) +! (8sz `SizeT.mul` i));
}

ghost fn back_item (b: ptr) (i: SizeT.t{SizeT.v i < 4})
  requires exists* v. struct_pair_pts_to ((b +! struct_pairs_offsetof_items) +! (8sz `SizeT.mul` i)) 1.0R v
  ensures  exists* v. struct_pair_pts_to (item b i) 1.0R v
{
  rewrite each ((b +! struct_pairs_offsetof_items) +! (8sz `SizeT.mul` i)) as item b i;
}
