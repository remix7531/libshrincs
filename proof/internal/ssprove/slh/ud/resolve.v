(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.resolve

    The operations of the hybrid endpoints and of the leg reduction. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.static_batch.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model bridge.table
  games wots.classes wots.schedule ud.model ud.games ud.reduction.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains.

Lemma slh_ud_game_gen hedged q_s s V :
  resolve (slh_ud_game hedged q_s s V)
    (slh_GEN, ('unit, slh_public_key)) tt = slh_ud_gen_body s.
Proof. by rewrite /resolve /slh_ud_game /= coerce_kleisliE. Qed.

Lemma slh_ud_game_sign hedged q_s s V cm :
  resolve (slh_ud_game hedged q_s s V)
    (slh_SIGN, (slh_message, 'option slh_signature)) cm =
  slh_ud_sign_body s hedged q_s cm.
Proof. by rewrite /resolve /slh_ud_game /= coerce_kleisliE. Qed.

Lemma slh_ud_game_check hedged q_s s V c :
  resolve (slh_ud_game hedged q_s s V)
    (slh_CHECK, (slh_message × slh_signature, 'bool)) c = slh_ud_check s V c.
Proof. by rewrite /resolve /slh_ud_game /= coerce_kleisliE. Qed.

Lemma R_slh_ud_gen hedged q_s s V :
  resolve (R_slh_ud hedged q_s s V)
    (slh_GEN, ('unit, slh_public_key)) tt = slh_ud_red_gen s.
Proof. by rewrite /resolve /R_slh_ud /= coerce_kleisliE. Qed.

Lemma R_slh_ud_sign hedged q_s s V cm :
  resolve (R_slh_ud hedged q_s s V)
    (slh_SIGN, (slh_message, 'option slh_signature)) cm =
  slh_ud_sign_body s.+1 hedged q_s cm.
Proof. by rewrite /resolve /R_slh_ud /= coerce_kleisliE. Qed.

Lemma R_slh_ud_check hedged q_s s V c :
  resolve (R_slh_ud hedged q_s s V)
    (slh_CHECK, (slh_message × slh_signature, 'bool)) c = slh_ud_check s.+1 V c.
Proof. by rewrite /resolve /R_slh_ud /= coerce_kleisliE. Qed.
