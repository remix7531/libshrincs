(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.common.stateful_projection

    The full SHRINCS functions agree with their stateful projections
    when key generation supplies the computed stateless root, signing
    selects an available stateful leaf, or verification sees a stateful
    indicator. These facts depend on neither proof backend. *)

From mathcomp Require Import boot order algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs Require Import spec.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma shrincs_keygen_stateful_projection (seed : Bytes 48) (sf_structure : Bytes 2)
    (sl_root : Bytes 16) :
  xmss_node (slice seed 0 16) (uint U32 0) (uint U32 SPHX_XMSS_HEIGHT)
    (slice seed 32 16) (uint U8 (SPHX_LAYER_COUNT - 1)) (uint U64 0) = Some sl_root ->
  shrincs_keygen seed sf_structure = shrincs_sf_keygen seed sf_structure sl_root.
Proof.
intros hroot.
unfold shrincs_keygen, shrincs_sf_keygen.
rewrite hroot.
reflexivity.
Qed.

Lemma shrincs_sign_stateful_projection (message ctx : seq UInt8)
    (shrincs_seckey : Bytes 82) (state_ctr : option UInt64) (opt_rand : option (Bytes 16))
    (leaf_index : UInt64) (leaf_height : UInt8) :
  shrincs_sf_leaf_select (slice shrincs_seckey 64 2) state_ctr = Some (leaf_index, leaf_height) ->
  shrincs_sign message ctx shrincs_seckey state_ctr opt_rand
    = shrincs_sf_sign message ctx shrincs_seckey state_ctr.
Proof.
intros hleaf.
unfold shrincs_sign, shrincs_sf_sign.
rewrite hleaf.
reflexivity.
Qed.

Lemma shrincs_verify_stateful_projection (message ctx : seq UInt8)
    (shrincs_pubkey : Bytes 48) (indicator : UInt8) (rest : seq UInt8) :
  (indicator == uint U8 FXMSS_HEIGHT) = false ->
  shrincs_verify message (indicator :: rest) ctx shrincs_pubkey
    = shrincs_sf_verify message (indicator :: rest) ctx shrincs_pubkey.
Proof.
intros hindicator.
unfold shrincs_verify, shrincs_sf_verify.
rewrite hindicator.
reflexivity.
Qed.
