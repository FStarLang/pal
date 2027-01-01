module Pulse.Lib.C.Palow.ConstSeq

module L = FStar.List.Tot
module Seq = FStar.Seq

let const_seq xs = Seq.seq_of_list xs

let const_seq_len xs = ()

let const_seq_index xs i = FStar.Seq.Properties.lemma_seq_of_list_index xs i

let rec list_cases_index (#a: Type) (xs: list a) (k: int) (i: nat)
  : Lemma (requires i < L.length xs)
          (ensures list_cases xs k (k + i) (L.index xs i))
          (decreases xs) =
  match xs with
  | x :: tl -> if i > 0 then list_cases_index tl (k + 1) (i - 1)

let const_seq_cases #a xs =
  introduce forall (i: nat). i < Seq.length (const_seq xs) ==>
      list_cases xs 0 i (Seq.index (const_seq xs) i)
  with introduce _ ==> _
  with (const_seq_index xs i; list_cases_index xs 0 i);
  norm_spec [delta_only [`%list_cases]; zeta; iota; primops]
    (forall (i: nat). {:pattern (Seq.index (const_seq xs) i)}
       i < Seq.length (const_seq xs) ==> list_cases xs 0 i (Seq.index (const_seq xs) i))
