module Pulse.Lib.C.Palow.Refined

#lang-pulse
open Pulse
open Pulse.Lib.C.Palow.Ptr

let refined_pts #a pts r x q v = pts x q v ** pure (r v)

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
{
  fold (refined_pts pts r x q v);
}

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
{
  unfold (refined_pts pts r x q v);
}

ghost fn name_value
  (#a: Type0)
  (pts: a -> slprop)
  (#v: erased a)
  requires pts v
  ensures  exists* (joined: a). pts joined ** pure (joined == reveal v)
{
  ()
}

let named #a x = x

let named_eq #a x = ()

ghost fn name_value_refined
  (#a: Type0)
  (pts: a -> slprop)
  (#v: erased a)
  requires pts v
  ensures  exists* (joined: (x: a{x == reveal v})). pts (named joined)
{
  rewrite (pts v) as (pts (named #a (reveal v)));
}
