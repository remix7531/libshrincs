(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.security

    The literal full-SHRINCS experiment reduces to two shared PRF advantages
    and the stateful and stateless post-PRF routes. The canonical forger's
    ideal success is zero, so each hop is charged only on the real side. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From mathcomp Require Import reals distr.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment
  prf.reduction prf.schedule prf.literal_hop prf.message_hop
  guard.path_rom router.split.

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
