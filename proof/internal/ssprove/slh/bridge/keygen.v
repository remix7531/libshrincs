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
From Shrincs.internal.ssprove.fxmss Require Import theorem.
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
