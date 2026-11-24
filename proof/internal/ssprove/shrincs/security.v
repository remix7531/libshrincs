(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.security

    The literal full-SHRINCS experiment reduces to two shared PRF advantages
    and the stateful and stateless post-PRF routes. The stateful route is
    bounded by digest collisions, reprogramming and primitive advantages;
    the stateless route reduces to the ideal-key SLH advantage.
    The canonical forger's ideal success is zero, so each hop is charged
    only on the real side. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical.
From mathcomp Require Import reals distr.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params bound.post_prf.
From Shrincs.internal.ssprove.slh Require Import games.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment
  prf.reduction prf.schedule prf.literal_hop prf.message_hop
  guard.path_rom router.split router.stateful router.stateful_bound
  router.stateless router.stateless_bound.

Import PackageNotation Num.Theory Order.POrderTheory GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Lemma shrincs_post_prf_reduction hedged q_s q_h LA c vc :
  let A := shrincs_forger hedged LA c vc in
  AdvOf (shrincs_eucma_game hedged q_s q_h) A <=
    AdvOf (prf.PRF_game shrincs_khf_prf shrincs_prf_budget)
      (A ∘ shrincs_R_prf hedged q_s q_h true) +
    AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
      (A ∘ shrincs_R_prf_msg hedged q_s q_h true) +
    Pr' (A ∘ shrincs_post_prf_route_game hedged q_s q_h false true) true +
    Pr' (A ∘ shrincs_post_prf_route_game hedged q_s q_h true true) true.
Proof.
cbv zeta.
set A := shrincs_forger hedged LA c vc.
have va : ValidPackage (loc A) shrincs_prf_interface A_export A := pack_valid A.
have hp (G H : nom_package) :
    Pr' (A ∘ G) true <= Adv G H A + Pr' (A ∘ H) true.
{ by rewrite AdvE -lerBlDr ler_norm. }

rewrite /A shrincs_advantage_success.
fold A.
eapply le_trans; first exact: (hp
  (shrincs_eucma_game hedged q_s q_h true)
  (shrincs_post_prf_game hedged q_s q_h true)).
rewrite -addrA.
apply: lerD.
- (* The real-side distance uses each shared PRF reduction once. *)
  eapply le_trans; first exact: (Adv_triangle
    (G2 := shrincs_sampledkey_game hedged q_s q_h true)).
  rewrite (shrincs_prf_advantage hedged q_s q_h true A va).
  rewrite (shrincs_prf_msg_advantage hedged q_s q_h true A va).
  exact: lexx.
- exact: shrincs_post_prf_split va.
Qed.

Lemma shrincs_forger_terminal hedged LA c vc :
  terminal_adversary (shrincs_message × shrincs_signature) path_rom.FORGE
    (shrincs_forger hedged LA c vc).
Proof.
exists c.
by rewrite /shrincs_forger /path_rom.canonical_forger /resolve /= coerce_kleisliE.
Qed.

(** The stateful route pays its post-PRF suffix once; the remaining probability
    is the stateless route. *)
Lemma shrincs_stateful_reduction hedged q_s q_h LA c vc :
  let A := shrincs_forger hedged LA c vc in
  let Q := shrincs_fxmss_resources_of q_s q_h in
  let B := A ∘ shrincs_R_stateful hedged q_s q_h in
  AdvOf (shrincs_eucma_game hedged q_s q_h) A <=
    AdvOf (prf.PRF_game shrincs_khf_prf shrincs_prf_budget)
      (A ∘ shrincs_R_prf hedged q_s q_h true) +
    AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
      (A ∘ shrincs_R_prf_msg hedged q_s q_h true) +
    ((shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R) +
    (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
      ((2 ^ 128)%nat)%:R +
    shrincs_fxmss_primitive_cost Q B) +
    Pr' (A ∘ shrincs_post_prf_route_game hedged q_s q_h true true) true.
Proof.
cbv zeta.
eapply le_trans; first exact: (shrincs_post_prf_reduction hedged q_s q_h LA c vc).
apply: lerD; last exact: lexx.
apply: lerD; first exact: lexx.
apply: shrincs_stateful_route_bound.
exact: shrincs_forger_terminal.
Qed.

(** Each shared PRF and stateful cost is charged once. The remaining
    stateless term is the ideal-key SLH advantage of the routed forger. *)
Theorem shrincs_composition_bound hedged q_s q_h LA c vc :
  let A := shrincs_forger hedged LA c vc in
  let Q := shrincs_fxmss_resources_of q_s q_h in
  let B := A ∘ shrincs_R_stateful hedged q_s q_h in
  AdvOf (shrincs_eucma_game hedged q_s q_h) A <=
    AdvOf (prf.PRF_game shrincs_khf_prf shrincs_prf_budget)
      (A ∘ shrincs_R_prf hedged q_s q_h true) +
    AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
      (A ∘ shrincs_R_prf_msg hedged q_s q_h true) +
    ((shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R) +
    (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
      ((2 ^ 128)%nat)%:R +
    shrincs_fxmss_primitive_cost Q B) +
    AdvOf (slh_ideal_eucma_game hedged q_s)
      (A ∘ shrincs_R_stateless hedged q_s q_h).
Proof.
cbv zeta.
eapply le_trans; first exact: (shrincs_stateful_reduction hedged q_s q_h LA c vc).
apply: lerD; first exact: lexx.
have eA : as_nom (shrincs_forger hedged LA c vc) =
    as_nom (shrincs_forger false LA c vc)
  by apply: eq_nom_package; reflexivity.
rewrite eA.
exact: shrincs_stateless_route_bound.
Qed.
