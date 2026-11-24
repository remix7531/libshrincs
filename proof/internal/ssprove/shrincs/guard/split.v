(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.guard.split

    The route filter leaves initialization, signing and hashing independent
    of the experiment bit. Missing setup aborts before the terminal verdict. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment router.split.
From mathcomp.experimental_reals Require Import distr.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_route_gen_guard hedged q_s q_h route sp answer :
  AdvOf (shrincs_post_prf_route_game hedged q_s q_h route)
    (guard_calls (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp 1 answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
by rewrite !shrincs_route_resolve_gen.
Qed.

Lemma shrincs_route_sign_guard hedged q_s q_h route request n answer :
  AdvOf (shrincs_post_prf_route_game hedged q_s q_h route)
    (guard_calls (mkopsig path_rom.SIGN (shrincs_message × 'bool)
      ('option shrincs_signature)) request n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
by rewrite !shrincs_route_resolve_sign.
Qed.

Lemma shrincs_route_hash_guard hedged q_s q_h route x n answer :
  AdvOf (shrincs_post_prf_route_game hedged q_s q_h route)
    (guard_calls (mkopsig path_rom.HASH fxmss_sf_hash_input
      ('option (bytes 32))) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
by rewrite !shrincs_route_resolve_hash.
Qed.

Lemma shrincs_route_forge_no_setup hedged q_s q_h route candidate answer :
  AdvOf (shrincs_post_prf_route_game hedged q_s q_h route)
    (guard_calls (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature)
      'bool) candidate 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
rewrite /guard_repeat /= !shrincs_route_resolve_forge.
rewrite /shrincs_route_forge_body /shrincs_prf_check_body.
by rewrite !Pr_code_get /=.
Qed.
