(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.model.hypertree

    A hypertree signature threads recovered XMSS roots through successive
    layers. Each layer consumes nine low bits of the combined leaf index. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.xmss.

Unset Implicit Arguments.

Section Hypertree.
Context (P : slh_params).

Definition shrincs_slh_layer_coord layer index : shrincs_slh_coord :=
  (layer, index %/ 2 ^ slh_xmss_height, index %% 2 ^ slh_xmss_height).

Fixpoint shrincs_slh_layers_sign (count : nat) (pp : slh_PP P) (sk : slh_Key P)
    (layer index : nat) (message : slh_N P) :
    seq (shrincs_slh_xmss_signature P) :=
  if count is count'.+1 then
    let a := shrincs_slh_layer_coord layer index in
    let signature := shrincs_slh_xmss_sign P pp sk a message in
    signature :: shrincs_slh_layers_sign count' pp sk layer.+1
      (index %/ 2 ^ slh_xmss_height)
      (shrincs_slh_xmss_recover P pp a message signature)
  else [::].

Fixpoint shrincs_slh_layers_recover (pp : slh_PP P) (layer index : nat)
    (message : slh_N P)
    (signature : seq (shrincs_slh_xmss_signature P)) :=
  if signature is component :: rest then
    shrincs_slh_layers_recover pp layer.+1 (index %/ 2 ^ slh_xmss_height)
      (shrincs_slh_xmss_recover P pp (shrincs_slh_layer_coord layer index)
        message component) rest
  else message.

Lemma shrincs_slh_layers_sign_length count pp sk layer index message :
  size (shrincs_slh_layers_sign count pp sk layer index message) = count.
Proof.
by elim: count layer index message => [|count ih] layer index message //=;
  rewrite ih.
Qed.

Definition shrincs_slh_hypertree_sign pp sk index message :
    shrincs_slh_hypertree_signature P :=
  Tuple (introT eqP (shrincs_slh_layers_sign_length
    slh_layer_count pp sk 0 index message)).

Definition shrincs_slh_hypertree_recover pp index message
    (signature : shrincs_slh_hypertree_signature P) :=
  shrincs_slh_layers_recover pp 0 index message signature.

Lemma shrincs_slh_layers_recover_sign_step count pp sk layer index message :
  shrincs_slh_layers_recover pp layer index message
    (shrincs_slh_layers_sign count.+1 pp sk layer index message) =
  let a := shrincs_slh_layer_coord layer index in
  let message' := shrincs_slh_xmss_recover P pp a message
    (shrincs_slh_xmss_sign P pp sk a message) in
  shrincs_slh_layers_recover pp layer.+1 (index %/ 2 ^ slh_xmss_height) message'
    (shrincs_slh_layers_sign count pp sk layer.+1
      (index %/ 2 ^ slh_xmss_height) message').
Proof. by []. Qed.

Lemma shrincs_slh_layers_correct count pp sk layer index message :
  shrincs_slh_layers_recover pp layer index message
    (shrincs_slh_layers_sign count.+1 pp sk layer index message) =
  shrincs_slh_xmss_node P pp sk
    ((layer + count)%nat, index %/ (2 ^ slh_xmss_height) ^ count.+1, 0)
    slh_xmss_height 0.
Proof.
elim: count layer index message => [|count ih] layer index message.
- (* One layer recovers its XMSS root. *)
  rewrite shrincs_slh_layers_recover_sign_step /=.
  rewrite shrincs_slh_xmss_correct_root.
  + by rewrite /shrincs_slh_layer_coord /= ltn_pmod.
  + by rewrite /shrincs_slh_layer_coord addn0 expn1.
- (* The next layer consumes the current leaf-index digits. *)
  rewrite shrincs_slh_layers_recover_sign_step.
  cbn zeta.
  rewrite ih.
  by rewrite addSnnS -divnMA -expnS.
Qed.

Lemma shrincs_slh_hypertree_correct pp sk index message :
  index < 2 ^ (slh_xmss_height * slh_layer_count) ->
  shrincs_slh_hypertree_recover pp index message
    (shrincs_slh_hypertree_sign pp sk index message) =
  shrincs_slh_xmss_node P pp sk (4, 0, 0) slh_xmss_height 0.
Proof.
move=> hi.
change (shrincs_slh_layers_recover pp 0 index message
  (shrincs_slh_layers_sign 4.+1 pp sk 0 index message) =
  shrincs_slh_xmss_node P pp sk (4, 0, 0) slh_xmss_height 0).
rewrite shrincs_slh_layers_correct -expnM divn_small //.
Qed.

End Hypertree.
