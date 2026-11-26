(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.sampling.hop_resolve

    The SIGN and CHECK operations of the filtered endpoint and of the hop
    reduction, as plain codes. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model
  bridge.table games.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  filter hop.

Import PackageNotation.
#[local] Open Scope package_scope.

#[local] Arguments smtcr.SMTCR_game : simpl never.
Local Opaque smtcr.SMTCR_game.
Local Opaque slh_sample_keys slh_secret_schedule slh_model_root slh_model_sign.

Lemma slh_sign_resolve (hedged : bool) (q_s : nat) (K : slh_filter) cm :
  resolve (slh_filtered_game hedged q_s K)
    (slh_SIGN, (slh_message, 'option slh_signature)) cm =
  slh_sign_body hedged q_s cm.
Proof.
rewrite /resolve /slh_filtered_game /=.
rewrite coerce_kleisliE.
reflexivity.
Qed.

Lemma slh_check_resolve (hedged : bool) (q_s : nat) (K : slh_filter) c :
  resolve (slh_filtered_game hedged q_s K)
    (slh_CHECK, (slh_message × slh_signature, 'bool)) c =
  slh_filtered_check K c.
Proof.
rewrite /resolve /slh_filtered_game /=.
rewrite coerce_kleisliE.
reflexivity.
Qed.

Lemma slh_tcr_sign_resolve (hop : slh_tcr_hop) (hok : slh_tcr_hop_ok hop)
    (hedged : bool) (q_s : nat) (K : slh_filter) cm :
  resolve (R_slh_tcr hop hok hedged q_s K)
    (slh_SIGN, (slh_message, 'option slh_signature)) cm =
  slh_sign_body hedged q_s cm.
Proof.
rewrite /resolve /R_slh_tcr /=.
rewrite coerce_kleisliE.
reflexivity.
Qed.

Lemma slh_tcr_check_resolve (hop : slh_tcr_hop) (hok : slh_tcr_hop_ok hop)
    (hedged : bool) (q_s : nat) (K : slh_filter) c :
  resolve (R_slh_tcr hop hok hedged q_s K)
    (slh_CHECK, (slh_message × slh_signature, 'bool)) c =
  slh_tcr_check hop K c.
Proof.
rewrite /resolve /R_slh_tcr /=.
rewrite coerce_kleisliE.
reflexivity.
Qed.
