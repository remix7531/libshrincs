(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.model.correct

    Full functional correctness composes the literal stateless proof with
    the stateful projection. Stateless signing is total on the message
    domain. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia.
From Shrincs Require Import spec.
From Shrincs.internal.common Require Import stateful_projection.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.fxmss Require Import
  theorem correct model.wire bridge.keygen.
From Shrincs.internal.ssprove.slh Require Import
  bridge.nodes bridge.keygen bridge.slh.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma shrincs_full_verify_stateful message signature ctx pubkey :
  shrincs_sf_verify message signature ctx pubkey = true ->
  shrincs_verify message signature ctx pubkey = true.
Proof.
rewrite /shrincs_sf_verify /shrincs_verify.
case: shrincs_sf_message_domain; last discriminate.
case: signature => [|indicator rest]; first discriminate.
case hind: (indicator == uint U8 FXMSS_HEIGHT); last by [].
by rewrite /shrincs_sf_parse hind.
Qed.

Lemma shrincs_full_stateless_total message ctx (seckey : Bytes 82) state random :
  shrincs_sf_message_domain message ctx ->
  shrincs_sf_leaf_select (slice seckey 64 2) state = None ->
  exists signature, shrincs_sign message ctx seckey state random = Some signature.
Proof.
move=> hdom hleaf.
have /andP [/Z.leb_le hm hc] := hdom.
have hlen : (Z.of_nat (size (int_to_bytes (uint U8 0) 1 ++
  int_to_bytes (uint U8 (size ctx)) 1 ++ ctx ++ slice seckey 66 16 ++ message)) <=
  2^61 - 81)%Z.
{ rewrite !size_cat !size_tuple !addnE !Znat.Nat2Z.inj_add.
  move/leP: hc => hc.
  lia. }
have [sig hs] := @shrincs_slh_spec_sign_total (slice seckey 66 16 ++ message) ctx
  (slice seckey 0 16) (slice seckey 16 16) (slice seckey 32 16)
  (slice seckey 48 16) random hc hlen.
rewrite /shrincs_sign hdom hleaf hs.
eexists; reflexivity.
Qed.

Lemma shrincs_full_sign_correct seed structure seckey pubkey message ctx
    state random signature :
  shrincs_keygen seed structure = Some (seckey, pubkey) ->
  shrincs_sign message ctx seckey state random = Some signature ->
  shrincs_verify message signature ctx pubkey = true.
Proof.
move=> hk hs.
have hrange : shrincs_slh_spec_node_range 9 0.
{ rewrite /shrincs_slh_spec_node_range.
  repeat split; lia. }
have [root hroot] := shrincs_slh_spec_xmss_node_total
  (slice seed 0 16) (slice seed 32 16) (uint U8 4) (uint U64 0) hrange.
have hksf := hk.
rewrite (shrincs_keygen_stateful_projection seed structure root hroot) in hksf.
case hleaf: (shrincs_sf_leaf_select (slice seckey 64 2) state) => [[i h]|].
- (* An available leaf selects the stateful signer and verifier. *)
  apply: shrincs_full_verify_stateful.
  have hsign : shrincs_sf_sign message ctx seckey state = Some signature.
  { rewrite -(shrincs_sign_stateful_projection
      message ctx seckey state random i h hleaf).
    exact hs. }
  exact: (@fxmss_sign_correct seed structure root seckey pubkey
    message ctx state signature hksf hsign).
- (* Exhaustion selects SLH with the stateful root bound into the message. *)
  have hrootkey := shrincs_full_keygen_stateless_root hk.
  have hpubkey := shrincs_full_keygen_pubkey hk.
  move: hs; rewrite /shrincs_sign.
  case hdom: (shrincs_sf_message_domain message ctx); last discriminate.
  rewrite hleaf.
  case hsl: (slh_dsa_sign _ _ _ _ _ _ _) => [sl_sig|]; last discriminate.
  move=> hs.
  have he := congr1 (@odflt _ [::]) hs.
  change (int_to_bytes (uint U8 FXMSS_HEIGHT) 1 ++ sl_sig = signature) in he.
  have hv := shrincs_slh_spec_correct hrootkey hsl.
  have [hpp [hslroot hsfroot]] := shrincs_fxmss_spec_pubkey_fields seckey.
  rewrite -he shrincs_fxmss_spec_int_to_byte /shrincs_verify hdom hpubkey
    hpp hslroot hsfroot.
  change ((if uint U8 FXMSS_HEIGHT == uint U8 FXMSS_HEIGHT then
    slh_dsa_verify (slice seckey 66 16 ++ message) sl_sig ctx
      (slice seckey 32 16) (slice seckey 48 16)
    else false) = true).
  by rewrite eqxx.
Qed.

Lemma shrincs_full_correct :
  (forall (seed : Bytes 48) (sf_structure : Bytes 2),
     let tree_shape := nth (uint U8 0) sf_structure 0 in
     let tree_depth := Z.to_nat (wunsigned (nth (uint U8 0) sf_structure 1)) in
     ((tree_shape == FXMSS_SHAPE_BALANCED) && (1 <= tree_depth <= 64)%nat
     || (tree_shape == FXMSS_SHAPE_UNBALANCED) && (1 <= tree_depth)%nat)%bool ->
     exists seckey pubkey,
       shrincs_keygen seed sf_structure = Some (seckey, pubkey))
  /\
  (forall seed sf_structure seckey pubkey message ctx state opt_rand signature,
     shrincs_keygen seed sf_structure = Some (seckey, pubkey) ->
     shrincs_sign message ctx seckey state opt_rand = Some signature ->
     shrincs_verify message signature ctx pubkey = true).
Proof.
split.
- exact: shrincs_full_keygen_total.
- exact: shrincs_full_sign_correct.
Qed.
