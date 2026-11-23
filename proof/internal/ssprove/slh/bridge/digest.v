(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.digest

    The literal digest parser produces bounded coordinates for every SHA
    output. The base conversion maintains a bounded bit accumulator. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia.
From Shrincs Require Import spec.
From Shrincs.internal.ssprove Require Import shape.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma shrincs_slh_spec_digest_range R pk root message :
  let: (_, tree, leaf) := slh_dsa_digest_message R pk root message in
  (0 <= wunsigned tree < 2^36)%Z /\ (0 <= wunsigned leaf < 2^9)%Z.
Proof.
rewrite /slh_dsa_digest_message.
cbn zeta.
set t := wunsigned (int_from_bytes U64 (slice (H_msg_sl R pk root message)
  FORS_DIGEST_SIZE SPHX_DIGEST_TREE_INDEX_SIZE)).
set l := wunsigned (int_from_bytes U32 (slice (H_msg_sl R pk root message)
  (FORS_DIGEST_SIZE + SPHX_DIGEST_TREE_INDEX_SIZE) SPHX_DIGEST_LEAF_INDEX_SIZE)).
change ((0 <= wunsigned (wrepr U64 (t mod 2^36)) < 2^36)%Z /\
  (0 <= wunsigned (wrepr U32 (l mod 2^9)) < 2^9)%Z).
have ht := Z.mod_pos_bound t (2^36)%Z ltac:(lia).
have hl := Z.mod_pos_bound l (2^9)%Z ltac:(lia).
have ht64 : (0 <= t mod 2^36 < wbase U64)%Z.
{ change (0 <= t mod 2^36 < 2^64)%Z; lia. }
have hl32 : (0 <= l mod 2^9 < wbase U32)%Z.
{ change (0 <= l mod 2^9 < 2^32)%Z; lia. }
rewrite (wunsigned_repr_small ht64) (wunsigned_repr_small hl32).
by split.
Qed.

Lemma shrincs_slh_spec_fill_range (v : nat -> nat) b fuel j acc bits :
  (forall i, v i < 256) -> (b <= fuel + bits)%coq_nat -> acc < (expn 2 bits) ->
  let: (_, acc', bits') :=
    while fuel (fun '(_, _, n) => n < b)
      (fun '(j, a, n) => (j+1, a*(expn 2 8)+v j, n+8)) (j, acc, bits) in
  (b <= bits')%coq_nat /\ acc' < (expn 2 bits').
Proof.
move=> hv.
elim: fuel j acc bits => [|fuel ih] j acc bits hbudget hacc.
- cbn [while].
  split; first (move: hbudget; rewrite add0n; by []).
  exact hacc.
- cbn [while].
  case hb: (bits < b).
  + apply ih; first (rewrite !addnE in hbudget *; lia).
    rewrite expnD.
    have hvj := hv j.
    move/ltP: hacc => hacc.
    move/ltP: hvj => hvj.
    apply/ltP.
    change (acc * 256 + v j < (expn 2 bits) * 256)%coq_nat.
    rewrite !addnE !mulnE.
    lia.
  + split; last exact hacc.
    have hb' : b <= bits by rewrite leqNgt hb.
    exact: (elimT leP hb').
Qed.

Definition shrincs_slh_spec_base_range b (state : seq nat * nat * nat * nat) :=
  let: (digits, _, acc, bits) := state in
  all (fun d => d < expn 2 b) digits /\ acc < expn 2 bits.

Lemma shrincs_slh_spec_base_step_range v b state k :
  (forall i, v i < 256) -> shrincs_slh_spec_base_range b state ->
  shrincs_slh_spec_base_range b (base_2b_step v b state k).
Proof.
move=> hv.
case: state => [[[digits j] acc] bits] [hd ha].
rewrite /base_2b_step.
have hbudget : (b <= b + bits)%coq_nat by rewrite addnE; lia.
have hf := @shrincs_slh_spec_fill_range v b b j acc bits hv hbudget ha.
case he: (while b _ _ _) => [[j' acc'] bits'].
rewrite he in hf.
move: hf => [hb ha'].
change (all (fun d => d < expn 2 b)
  (set_nth 0 digits k (acc' %/ expn 2 (bits'-b))) /\
  acc' %% expn 2 (bits'-b) < expn 2 (bits'-b)).
have hpos : 0 < expn 2 (bits'-b) by rewrite expn_gt0.
split; last exact: ltn_pmod _ hpos.
have hbb : b <= bits' := introT leP hb.
have hnew : acc' %/ expn 2 (bits'-b) < expn 2 b.
{ by rewrite ltn_divLR // -expnD addnC subnK. }
apply/(all_nthP 0) => i hi.
rewrite nth_set_nth.
change ((if i == k then acc' %/ expn 2 (bits'-b) else nth 0 digits i) < expn 2 b).
case: ifP => hik; first exact hnew.
case: (ltnP i (size digits)) => hid.
- exact: (elimT (all_nthP 0) hd i hid).
- by rewrite nth_default // expn_gt0.
Qed.

Lemma shrincs_slh_spec_base_fold_range v b js state :
  (forall i, v i < 256) -> shrincs_slh_spec_base_range b state ->
  shrincs_slh_spec_base_range b (foldl (base_2b_step v b) state js).
Proof.
move=> hv.
elim: js state => [|j js ih] state hs; first exact hs.
apply: ih.
exact: shrincs_slh_spec_base_step_range hv hs.
Qed.

Lemma shrincs_slh_spec_base_range_all message b count :
  all (fun d => d < expn 2 b) (base_2b message b count).
Proof.
rewrite base_2bE.
have hv : forall i, byte_val (nth (uint U8 0) message i) < 256.
{ move=> i; exact: byte_val_lt. }
have hs : shrincs_slh_spec_base_range b (nseq count 0, 0, 0, 0).
{ split; last by [].
  by rewrite all_nseq expn_gt0 /= orbT. }
have hf := shrincs_slh_spec_base_fold_range (iota 0 count) hv hs.
case he: (foldl _ _ _) => [[[digits j] acc] bits].
rewrite he in hf.
exact hf.1.
Qed.

Lemma shrincs_slh_spec_base_digit_bound message b count i :
  nth 0 (base_2b message b count) i < expn 2 b.
Proof.
case: (ltnP i (size (base_2b message b count))) => hi.
- exact: (elimT (all_nthP 0) (shrincs_slh_spec_base_range_all message b count) i hi).
- by rewrite nth_default // expn_gt0.
Qed.
