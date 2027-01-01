module Pulse.Lib.C.Palow.Refined

(* ---------------------------------------------------------------------------
   A points-to that carries a fact about its value across the join of an `if`.

   Pulse joins two arms by matching points-tos on their `@@@mkey` pointer and
   turning a differing value into one that depends on the condition. A pure
   fact about that value is not matched: an arm-local fact survives only
   guarded by its arm's condition, and a fact about the value an arm left
   alone only as a hypothesis about the entry value. So a struct's `_refine`,
   true on both paths, comes out of a join true on neither.

   `refined_pts` puts the fact inside a keyed predicate. Each arm folds it
   before the join and the code after the `if` unfolds it, and the fact is
   then about whatever value the join chose. It is abstract so that Pulse
   matches it rather than unfolding it.
   --------------------------------------------------------------------------- *)

#lang-pulse
open Pulse
open Pulse.Lib.C.Palow.Ptr

val refined_pts
  (#a: Type0)
  (pts: ptr -> perm -> a -> slprop)
  (r: a -> prop)
  ([@@@mkey] x: ptr)
  (q: perm)
  (v: a)
  : slprop

ghost fn refined_fold
  (#a: Type0)
  (pts: ptr -> perm -> a -> slprop)
  (r: a -> prop)
  (x: ptr)
  (#q: perm)
  (#v: a)
  requires pts x q v
  requires pure (r v)
  ensures  refined_pts pts r x q v

ghost fn refined_unfold
  (#a: Type0)
  (pts: ptr -> perm -> a -> slprop)
  (r: a -> prop)
  (x: ptr)
  (#q: perm)
  (#v: a)
  requires refined_pts pts r x q v
  ensures  pts x q v
  ensures  pure (r v)

(* A fresh name for the value in a points-to, equal to it. *)
ghost fn name_value
  (#a: Type0)
  (pts: a -> slprop)
  (#v: erased a)
  requires pts v
  ensures  exists* (joined: a). pts joined ** pure (joined == reveal v)

(* The value a name of `name_value_refined` stands for: the value itself,
   under a head Pulse does not take apart. *)
val named (#a: Type0) (x: a) : a

val named_eq (#a: Type0) (x: a)
  : Lemma (named x == x)
          [SMTPat (named x)]

(* A fresh name for the value in a points-to, with the equation in the name's
   type. Where Pulse infers the join of an `if`, it replaces an arm's name by
   one common to both arms only if nothing else mentions it, so one
   constrained by a separate equation is kept apart and the other arm's value
   is then lost. Under `named`, Pulse does not match the name against what
   the other arm holds piece by piece, which would mix the two types. *)
ghost fn name_value_refined
  (#a: Type0)
  (pts: a -> slprop)
  (#v: erased a)
  requires pts v
  ensures  exists* (joined: (x: a{x == reveal v})). pts (named joined)
