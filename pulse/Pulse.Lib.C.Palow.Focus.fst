module Pulse.Lib.C.Palow.Focus

(* Taking the `k`th conjunct out of a `**`, proved once for a list of slprops:
   a wide struct's field focus is an instance of `focus_equiv`, and
   `unfold_refl` checks the instance by normalisation. *)

open Pulse
module T = FStar.Tactics.V2

let rec stars (l: list slprop) (last: slprop) : slprop =
  match l with
  | [] -> last
  | h :: t -> h ** stars t last

let rec nth (l: list slprop) (k: nat) : slprop =
  match l with
  | [] -> emp
  | h :: t -> if k = 0 then h else nth t (k - 1)

let rec remove_at (l: list slprop) (k: nat) : list slprop =
  match l with
  | [] -> []
  | h :: t -> if k = 0 then t else h :: remove_at t (k - 1)

let rec stars_focus (l: list slprop) (last: slprop) (k: nat)
  : Lemma (stars l last == nth l k ** stars (remove_at l k) last)
  = match l with
    | [] -> emp_unit last
    | h :: t ->
      if k = 0 then ()
      else begin
        stars_focus t last (k - 1);
        let n = nth t (k - 1) in
        let r = stars (remove_at t (k - 1)) last in
        star_assoc h n r;
        star_comm h n;
        star_assoc n h r
      end

let focus_equiv (l: list slprop) (last: slprop) (k: nat) (whole part rest: slprop)
  (_: squash (whole == stars l last))
  (_: squash (part == nth l k))
  (_: squash (rest == stars (remove_at l k) last))
  : slprop_equiv whole (part ** rest)
  = stars_focus l last k;
    slprop_equiv_ext whole (part ** rest) ()

(* `rewrite` is a keyword in Pulse. *)
let rewrite_equiv (p q: slprop) (pf: slprop_equiv p q)
  : stt_ghost unit emp_inames p (fun _ -> q)
  = Pulse.Lib.Core.rewrite p q pf

let unfold_refl (names: list string) : T.Tac unit =
  T.norm [delta_only (FStar.List.Tot.append names [`%stars; `%nth; `%remove_at]); zeta; iota; primops];
  T.trefl ()
