module Slots
#lang-pulse
open Pulse
open Pulse.Lib.C.Palow
open Pulse.Lib.C.Palow.Ptr
open Pulse.Lib.C.Palow.Scalar
open Pulse.Lib.C.Palow.CTypes
open Struct_slot
open Struct_bank

let elem (b: ptr) (i: SizeT.t) : ptr =
  if SizeT.v i < 4 then (b +! struct_bank_offsetof_slots) +! (16sz `SizeT.mul` i) else b

ghost fn at (b: ptr) (i: SizeT.t{SizeT.v i < 4})
  requires struct_slot_pts_to_uninit (elem b i)
  ensures  struct_slot_pts_to_uninit ((b +! struct_bank_offsetof_slots) +! (16sz `SizeT.mul` i))
{
  rewrite each elem b i as ((b +! struct_bank_offsetof_slots) +! (16sz `SizeT.mul` i));
}
