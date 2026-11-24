(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.hop

    The shared secret-derivation PRF replaces all stateful and stateless
    secret elements together. The literal path-game bridge is separate. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment
  prf.reduction prf.schedule prf.keys_simulation.

Import PackageNotation.
#[local] Open Scope package_scope.

Lemma shrincs_prf_keyed_advantage hedged q_s q_h bit (A : nom_package)
    (VA : ValidPackage (loc A) shrincs_prf_interface A_export A) :
  Adv (shrincs_keyed_game hedged q_s q_h bit)
      (shrincs_sampledkey_game hedged q_s q_h bit) A =
  Adv (prf.PRF_game shrincs_khf_prf shrincs_prf_budget true)
      (prf.PRF_game shrincs_khf_prf shrincs_prf_budget false)
      (A ∘ shrincs_R_prf hedged q_s q_h bit).
Proof.
rewrite (Adv_perfect_l (shrincs_R_prf_real hedged q_s q_h bit))
  (Adv_perfect_r (shrincs_R_prf_ideal hedged q_s q_h bit)).
by rewrite Adv_reduction.
Qed.
