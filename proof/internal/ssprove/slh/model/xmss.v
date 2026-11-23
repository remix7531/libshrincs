(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.model.xmss

    XMSS authenticates a WOTS-TW public key in a complete height-nine tree.
    Its typed signature stores the WOTS nodes and the bottom-up siblings. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle.

Unset Implicit Arguments.

Section Xmss.
Context (P : slh_params).

Definition shrincs_slh_xmss_leaf pp sk (a : shrincs_slh_coord) i :=
  shrincs_slh_wots_public P pp (a.1.1, a.1.2, i)
    (shrincs_slh_wots_secrets P pp sk (a.1.1, a.1.2, i)).

Definition shrincs_slh_xmss_hash pp (a : shrincs_slh_coord) h i l r :=
  slh_hash P pp (shrincs_slh_xmss_address a h i) [:: l; r].

Definition shrincs_slh_xmss_node pp sk a :=
  shrincs_slh_node (shrincs_slh_xmss_leaf pp sk a) (shrincs_slh_xmss_hash pp a).

Definition shrincs_slh_xmss_auth pp sk a : slh_xmss_height.-tuple (slh_N P) :=
  Tuple (introT eqP (shrincs_slh_auth_length (shrincs_slh_xmss_leaf pp sk a)
    (shrincs_slh_xmss_hash pp a) slh_xmss_height a.2)).

Definition shrincs_slh_xmss_sign pp sk a message : shrincs_slh_xmss_signature P :=
  (shrincs_slh_wots_sign P pp a message (shrincs_slh_wots_secrets P pp sk a),
    shrincs_slh_xmss_auth pp sk a).

Definition shrincs_slh_xmss_recover pp a message
    (signature : shrincs_slh_xmss_signature P) :=
  shrincs_slh_merkle_recover (shrincs_slh_xmss_hash pp a)
    slh_xmss_height a.2 signature.2
    (shrincs_slh_wots_recover P pp a message signature.1).

Lemma shrincs_slh_xmss_correct pp sk a message :
  shrincs_slh_xmss_recover pp a message (shrincs_slh_xmss_sign pp sk a message) =
  shrincs_slh_xmss_node pp sk a slh_xmss_height (a.2 %/ 2 ^ slh_xmss_height).
Proof.
rewrite /shrincs_slh_xmss_recover /shrincs_slh_xmss_sign /=
  shrincs_slh_wots_correct.
case: a => [[layer tree] index].
exact: shrincs_slh_merkle_correct.
Qed.

Lemma shrincs_slh_xmss_correct_root pp sk a message :
  a.2 < 2 ^ slh_xmss_height ->
  shrincs_slh_xmss_recover pp a message (shrincs_slh_xmss_sign pp sk a message) =
  shrincs_slh_xmss_node pp sk a slh_xmss_height 0.
Proof. by move=> hi; rewrite shrincs_slh_xmss_correct divn_small. Qed.

End Xmss.
