(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.keygen

    Full key generation computes the stateless root and delegates the
    stateful part to its established projection. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt Lia.
From Shrincs Require Import spec.
From Shrincs.internal.common Require Import stateful_projection.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.fxmss Require Import theorem bridge.keygen.
From Shrincs.internal.ssprove.slh Require Import bridge.nodes.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma shrincs_full_keygen_total (seed : Bytes 48) (sf_structure : Bytes 2) :
  let tree_shape := nth (uint U8 0) sf_structure 0 in
  let tree_depth := Z.to_nat (wunsigned (nth (uint U8 0) sf_structure 1)) in
  ((tree_shape == FXMSS_SHAPE_BALANCED) && (1 <= tree_depth <= 64)%nat
  || (tree_shape == FXMSS_SHAPE_UNBALANCED) && (1 <= tree_depth)%nat)%bool ->
  exists seckey pubkey,
    shrincs_keygen seed sf_structure = Some (seckey, pubkey).
Proof.
cbn zeta.
move=> hshape.
have hrange : shrincs_slh_spec_node_range 9 0.
{ rewrite /shrincs_slh_spec_node_range.
  repeat split; lia. }
have [root hroot] := shrincs_slh_spec_xmss_node_total
  (slice seed 0 16) (slice seed 32 16) (uint U8 4) (uint U64 0) hrange.
rewrite (shrincs_keygen_stateful_projection seed sf_structure root hroot).
exact: (fxmss_keygen_total seed sf_structure root hshape).
Qed.

Local Opaque xmss_node fxmss_node.

Lemma shrincs_full_keygen_stateless_root seed structure seckey pubkey :
  shrincs_keygen seed structure = Some (seckey, pubkey) ->
  xmss_node (slice seckey 0 16) (uint U32 0) (uint U32 SPHX_XMSS_HEIGHT)
    (slice seckey 32 16) (uint U8 (SPHX_LAYER_COUNT - 1)) (uint U64 0) =
    Some (slice seckey 48 16).
Proof.
move=> hk.
rewrite /shrincs_keygen in hk.
case hshape: ((nth (uint U8 0) structure 0 == FXMSS_SHAPE_UNBALANCED) ||
  (nth (uint U8 0) structure 0 == FXMSS_SHAPE_BALANCED)) in hk; last discriminate.
case hroot: (xmss_node _ _ _ _ _ _) => [root|] in hk; last discriminate.
case hsf: (fxmss_node _ _ _ _ _ _) => [sf_root|] in hk; last discriminate.
have hsk := congr1 (fun x => (odflt (zeros 82, zeros 48) x).1) hk.
change ([tuple of slice seed 0 16 ++ slice seed 16 16 ++ slice seed 32 16 ++
  root ++ structure ++ sf_root] = seckey) in hsk.
rewrite -hsk.
set a := slice seed 0 16.
set b := slice seed 16 16.
set c := slice seed 32 16.
change (xmss_node (slice (a ++ b ++ c ++ root ++ structure ++ sf_root) 0 16)
  (uint U32 0) (uint U32 SPHX_XMSS_HEIGHT)
  (slice (a ++ b ++ c ++ root ++ structure ++ sf_root) (16+(16+0)) 16)
  (uint U8 (SPHX_LAYER_COUNT - 1)) (uint U64 0) =
  Some (slice (a ++ b ++ c ++ root ++ structure ++ sf_root) (16+(16+(16+0))) 16)).
by rewrite !slice_cat_tail !slice_cat_head.
Qed.

Lemma shrincs_full_keygen_pubkey seed structure seckey pubkey :
  shrincs_keygen seed structure = Some (seckey, pubkey) ->
  pubkey = shrincs_extract_pubkey seckey.
Proof.
move=> hk.
have hrange : shrincs_slh_spec_node_range 9 0.
{ rewrite /shrincs_slh_spec_node_range.
  repeat split; lia. }
have [root hroot] := shrincs_slh_spec_xmss_node_total
  (slice seed 0 16) (slice seed 32 16) (uint U8 4) (uint U64 0) hrange.
rewrite (shrincs_keygen_stateful_projection seed structure root hroot) in hk.
exact: (@shrincs_fxmss_spec_keygen_pubkey seed structure root seckey pubkey hk).
Qed.
