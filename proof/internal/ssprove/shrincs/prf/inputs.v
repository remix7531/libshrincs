(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.inputs

    The shared secret-seed PRF separates stateful chain starts, stateless
    chain starts and FORS secrets by address type. Both message randomizers
    are members of the same keyed family, distinguished by key padding. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.fxmss Require Import prf.inputs.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt Lia.

#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.

Definition shrincs_slh_wots_prf_input (pp : bytes 16) (layer : UInt8)
    (tree : UInt64) (keypair chain : UInt32) : kh_M shrincs_khf_prf :=
  (pp, tweak_of (WotsTwPrf layer tree keypair chain)).

Definition shrincs_slh_fors_prf_input (pp : bytes 16) (layer : UInt8)
    (tree : UInt64) (keypair index : UInt32) : kh_M shrincs_khf_prf :=
  (pp, tweak_of (ForsPrf layer tree keypair index)).

Lemma shrincs_slh_wots_prf_input_inj pp pp' l l' t t' k k' j j' :
  shrincs_slh_wots_prf_input pp l t k j =
    shrincs_slh_wots_prf_input pp' l' t' k' j' ->
  (pp, l, t, k, j) = (pp', l', t', k', j').
Proof. by case=> -> -> -> -> ->. Qed.

Lemma shrincs_slh_fors_prf_input_inj pp pp' l l' t t' k k' j j' :
  shrincs_slh_fors_prf_input pp l t k j =
    shrincs_slh_fors_prf_input pp' l' t' k' j' ->
  (pp, l, t, k, j) = (pp', l', t', k', j').
Proof. by case=> -> -> -> -> ->. Qed.

Lemma shrincs_prf_wots_fors_disjoint pp pp' l l' t t' k k' j j' :
  shrincs_slh_wots_prf_input pp l t k j <>
    shrincs_slh_fors_prf_input pp' l' t' k' j'.
Proof.
move/(congr1 (fun x : kh_M shrincs_khf_prf => x.2.1.1.1.2)).
by [].
Qed.

Lemma shrincs_prf_sf_wots_disjoint pp pp' a b d j l t k c :
  shrincs_fxmss_prf_input pp a b d j <>
    shrincs_slh_wots_prf_input pp' l t k c.
Proof.
move/(congr1 (fun x : kh_M shrincs_khf_prf => x.2.1.1.1.2)).
by [].
Qed.

Lemma shrincs_prf_sf_fors_disjoint pp pp' a b d j l t k c :
  shrincs_fxmss_prf_input pp a b d j <>
    shrincs_slh_fors_prf_input pp' l t k c.
Proof.
move/(congr1 (fun x : kh_M shrincs_khf_prf => x.2.1.1.1.2)).
by [].
Qed.

Lemma shrincs_slh_wots_prf_eval_eq sk pp l t k j :
  kh_eval shrincs_khf_prf sk (shrincs_slh_wots_prf_input pp l t k j) =
    PRF pp sk (WotsTwPrf l t k j).
Proof. by []. Qed.

Lemma shrincs_slh_fors_prf_eval_eq sk pp l t k j :
  kh_eval shrincs_khf_prf sk (shrincs_slh_fors_prf_input pp l t k j) =
    PRF pp sk (ForsPrf l t k j).
Proof. by []. Qed.

Definition shrincs_slh_prf_msg_input (r : bytes 16) (m : seq UInt8) :
    kh_M shrincs_khf_prf_msg := (false, r ++ m).

Lemma shrincs_slh_prf_msg_input_inj r r' m m' :
  shrincs_slh_prf_msg_input r m = shrincs_slh_prf_msg_input r' m' ->
  (r, m) = (r', m').
Proof.
move/(congr1 snd)=> he.
have hr := congr1 (fun s => slice s 0 16) he.
rewrite !slice_cat_head in hr.
subst r'.
by rewrite (jasmin_util.cat_inj_head he).
Qed.

Lemma shrincs_prf_msg_paths_disjoint pp a m r m' :
  shrincs_fxmss_prf_msg_input pp a m <> shrincs_slh_prf_msg_input r m'.
Proof. by move/(congr1 fst). Qed.

Lemma shrincs_slh_prf_msg_eval_eq (sk r : bytes 16) (m : seq UInt8) :
  Z.leb (Z.of_nat (size (r ++ m))) (Z.sub (Z.pow 2 61) 65) ->
  PRF_msg_sl sk r m =
    Some (kh_eval shrincs_khf_prf_msg sk (shrincs_slh_prf_msg_input r m)).
Proof.
move=> hm.
exact: shrincs_prf_msg_stateless_eq hm.
Qed.
