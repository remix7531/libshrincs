(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateless_bound

    Perfect stateless routing and the canonical SLH advantage bound. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules chain.ud games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import games instance scheme shape model.wire
  prf.inputs prf.schedule bridge.model bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.model
  prf.inputs prf.message prf.substitution prf.sampling prf.schedule router.split router.stateless router.stateless_sim router.stateless_oracles router.stateless_sign router.stateless_tails router.stateless_sign_sim router.stateless_forge router.stateless_forge_sim guard.path_rom.
From Shrincs.internal.ssprove.slh Require Import games params model.address
  bridge.table.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt Lia.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_stateless_route_perfect hedged q_s q_h :
  perfect shrincs_prf_interface
    (shrincs_post_prf_route_game hedged q_s q_h true true)
    (shrincs_R_stateless hedged q_s q_h ∘ slh_ideal_eucma_game hedged q_s true).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (shrincs_stateless_inv q_s 0)).
- change (Invariant shrincs_prf_locations
    (unionm shrincs_prf_locations slh_locations) (shrincs_stateless_inv q_s 0)).
  exact: shrincs_stateless_inv_invariant.
- move=> id S T arg has.
  fmap_invert has.
  + rewrite resolve_link shrincs_route_resolve_gen.
    have hr : resolve (shrincs_R_stateless hedged q_s q_h)
        (mkopsig path_rom.GEN shrincs_setup (bytes 48)) arg =
        shrincs_stateless_gen_body arg.
    { by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE. }
    rewrite hr.
    exact: r_shrincs_stateless_gen.
  + rewrite resolve_link shrincs_route_resolve_sign.
    have hr : resolve (shrincs_R_stateless hedged q_s q_h)
        (mkopsig path_rom.SIGN (shrincs_message × 'bool) ('option shrincs_signature)) arg =
        shrincs_stateless_sign_body hedged q_s arg.
    { by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE. }
    rewrite hr.
    exact: r_shrincs_stateless_sign.
  + rewrite resolve_link shrincs_route_resolve_hash.
    have hr : resolve (shrincs_R_stateless hedged q_s q_h)
        (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) arg =
        path_rom.hash_body (shrincs_rom_scheme false) q_h arg.
    { by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE. }
    rewrite hr (code_link_scheme shrincs_prf_locations _ _ _
      (ltac:(rewrite /path_rom.hash_body /path_rom.shared_lookup; ssprove_valid))).
    { rewrite /path_rom.hash_body /path_rom.shared_lookup. ssprove_valid. }
    exact: r_shrincs_stateless_hash.
  + rewrite resolve_link shrincs_route_resolve_forge.
    have hr : resolve (shrincs_R_stateless hedged q_s q_h)
        (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) arg =
        shrincs_stateless_check_body arg.
    { by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE. }
    rewrite hr.
    exact: r_shrincs_stateless_forge.
Qed.

Lemma shrincs_stateless_route_probability hedged q_s q_h (A : nom_package)
  (VA : ValidPackage (loc A) shrincs_prf_interface A_export A) :
  Pr' (A ∘ shrincs_post_prf_route_game hedged q_s q_h true true)%sep true =
  Pr' ((A ∘ shrincs_R_stateless hedged q_s q_h) ∘
    slh_ideal_eucma_game hedged q_s true)%sep true.
Proof.
rewrite (@perfect_Pr shrincs_prf_interface
  (shrincs_post_prf_route_game hedged q_s q_h true true)
  (shrincs_R_stateless hedged q_s q_h ∘ slh_ideal_eucma_game hedged q_s true)%sep
  A VA (shrincs_stateless_route_perfect hedged q_s q_h)).
by rewrite sep_link_assoc.
Qed.

Theorem shrincs_stateless_route_advantage hedged q_s q_h L c vc :
  Pr' (shrincs_forger false L c vc ∘
    shrincs_post_prf_route_game hedged q_s q_h true true)%sep true =
  AdvOf (slh_ideal_eucma_game hedged q_s)
    (shrincs_forger false L c vc ∘ shrincs_R_stateless hedged q_s q_h)%sep.
Proof.
rewrite shrincs_stateless_advantage_success.
apply: shrincs_stateless_route_probability.
Qed.

Corollary shrincs_stateless_route_bound hedged q_s q_h L c vc :
  (Pr' (shrincs_forger false L c vc ∘
    shrincs_post_prf_route_game hedged q_s q_h true true)%sep true <=
  AdvOf (slh_ideal_eucma_game hedged q_s)
    (shrincs_forger false L c vc ∘ shrincs_R_stateless hedged q_s q_h)%sep)%R.
Proof.
by rewrite shrincs_stateless_route_advantage.
Qed.
