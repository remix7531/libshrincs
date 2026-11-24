(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.literal_hop

    The literal path experiment is perfectly simulated by the keyed shared
    table. Replacing that table by uniform secrets costs one PRF advantage
    for the disjoint union of both paths' secret-derivation inputs. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment
  prf.reduction prf.schedule prf.literal_relation prf.literal_simulation
  prf.literal_sign_simulation prf.hop.

Import PackageNotation.
#[local] Open Scope package_scope.

Lemma shrincs_prf_literal_perfect hedged q_s q_h bit :
  perfect shrincs_prf_interface (shrincs_eucma_game hedged q_s q_h bit)
    (shrincs_keyed_game hedged q_s q_h bit).
Proof.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ shrincs_prf_literal_inv).
- exact: shrincs_prf_literal_invariant.
- intros id S T arg has.
  fmap_invert has.
  + (* GEN couples both path roots to the shared keyed table. *)
    rewrite /shrincs_keyed_game shrincs_prf_resolve_gen.
    rewrite /shrincs_eucma_game /path_rom.EUCMA_game /resolve /= coerce_kleisliE.
    exact: r_shrincs_prf_literal_gen.
  + (* SIGN preserves the shared log and the stateful leaf successor. *)
    rewrite /shrincs_keyed_game shrincs_prf_resolve_sign.
    rewrite /shrincs_eucma_game /path_rom.EUCMA_game /resolve /= coerce_kleisliE.
    exact: r_shrincs_prf_literal_sign.
  + (* HASH exposes the same stateful ROM table. *)
    rewrite /shrincs_keyed_game shrincs_prf_resolve_hash.
    rewrite /shrincs_eucma_game /path_rom.EUCMA_game /resolve /= coerce_kleisliE.
    exact: r_shrincs_prf_literal_hash.
  + (* FORGE applies the same literal verifier and terminal checks. *)
    rewrite /shrincs_keyed_game shrincs_prf_resolve_forge.
    rewrite /shrincs_eucma_game /path_rom.EUCMA_game /resolve /= coerce_kleisliE.
    exact: r_shrincs_prf_literal_forge.
Qed.

Lemma shrincs_prf_advantage hedged q_s q_h bit (A : nom_package)
    (VA : ValidPackage (loc A) shrincs_prf_interface A_export A) :
  Adv (shrincs_eucma_game hedged q_s q_h bit)
      (shrincs_sampledkey_game hedged q_s q_h bit) A =
  Adv (prf.PRF_game shrincs_khf_prf shrincs_prf_budget true)
      (prf.PRF_game shrincs_khf_prf shrincs_prf_budget false)
      (A ∘ shrincs_R_prf hedged q_s q_h bit).
Proof.
rewrite (Adv_perfect_l (shrincs_prf_literal_perfect hedged q_s q_h bit)).
exact: shrincs_prf_keyed_advantage.
Qed.
