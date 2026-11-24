(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.message_hop

    One shared message-PRF hop covers both signing paths. Memoization charges
    at most one backend query per admitted signing attempt. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment
  prf.reduction prf.message_real prf.message_simulation.

Import PackageNotation.
#[local] Open Scope package_scope.

Lemma shrincs_prf_msg_advantage hedged q_s q_h bit (A : nom_package)
    (VA : ValidPackage (loc A) shrincs_prf_interface A_export A) :
  Adv (shrincs_sampledkey_game hedged q_s q_h bit)
      (shrincs_post_prf_game hedged q_s q_h bit) A =
  Adv (prf.PRF_game shrincs_khf_prf_msg q_s true)
      (prf.PRF_game shrincs_khf_prf_msg q_s false)
      (A ∘ shrincs_R_prf_msg hedged q_s q_h bit).
Proof.
rewrite (Adv_perfect_l (shrincs_R_prf_msg_real hedged q_s q_h bit))
  (Adv_perfect_r (shrincs_R_prf_msg_ideal hedged q_s q_h bit)).
by rewrite Adv_reduction.
Qed.
