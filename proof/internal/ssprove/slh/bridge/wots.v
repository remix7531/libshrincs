(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.wots

    Literal WOTS-TW signing and recovery split the same hash chains at the
    bounded message digits. Fixed-width slices recover the signed nodes. *)

From mathcomp Require Import boot order algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs Require Import spec.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.slh Require Import bridge.digits.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma shrincs_slh_spec_digit_bound message i :
  nth 0 (wots_tw_message_to_indexes message) i < 16.
Proof.
case: (ltnP i (size (wots_tw_message_to_indexes message))) => hi.
- exact: (elimT (all_nthP 0) (shrincs_slh_spec_digits_range message) i hi).
- by rewrite nth_default.
Qed.

Lemma shrincs_slh_spec_chain_split node pk layer tree keypair chain digit :
  digit <= 15 ->
  wots_tw_chain_iter
    (wots_tw_chain_iter node 0 digit pk layer tree keypair chain)
    digit 15 pk layer tree keypair chain =
  wots_tw_chain_iter node 0 15 pk layer tree keypair chain.
Proof.
move=> hd.
have hi := iotaD 0 digit (15 - digit).
rewrite add0n subnKC // in hi.
by rewrite /wots_tw_chain_iter /range !subn0 hi foldl_cat.
Qed.

Lemma shrincs_slh_spec_wots_correct message sk pk layer tree keypair :
  wots_tw_pubkey_from_sig (wots_tw_sign message sk pk layer tree keypair)
    message pk layer tree keypair =
  wots_tw_pubkey_gen sk pk layer tree keypair.
Proof.
rewrite /wots_tw_pubkey_from_sig /wots_tw_sign /wots_tw_pubkey_gen.
congr (T_sl _ _ _).
apply: val_inj.
congr (flatten _).
change (map (@tval 16 u8)
  [seq wots_tw_chain_iter
    (slice (wots_tw_sign message sk pk layer tree keypair) (i * 16) 16)
    (nth 0 (wots_tw_message_to_indexes message) i) 15
    pk layer tree keypair (uint U32 i) | i <- iota 0 WOTS_TW_CHAIN_COUNT] =
  map (@tval 16 u8)
  [seq wots_tw_chain_iter (PRF pk sk (WotsTwPrf layer tree keypair (uint U32 i)))
    0 15 pk layer tree keypair (uint U32 i) | i <- iota 0 WOTS_TW_CHAIN_COUNT]).
apply: congr1.
apply/eq_in_map => i hi.
rewrite mem_iota add0n in hi.
move/andP: hi => [_ hi35].
rewrite /wots_tw_sign slice_flatten_rows (nth_map 0) ?size_iota //
  nth_iota // add0n.
apply: shrincs_slh_spec_chain_split.
exact: shrincs_slh_spec_digit_bound.
Qed.
