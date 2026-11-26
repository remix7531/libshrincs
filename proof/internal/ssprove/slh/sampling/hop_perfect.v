(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.sampling.hop_perfect

    The reduction of a stateless hop, linked with the collision game at bit
    [b], is perfectly equivalent to the endpoint filtered by the hybrid of the
    witness. The advantage between the filtered endpoint and its refinement is
    the advantage against the collision game. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model
  bridge.table games.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  filter rhl_eq hop hop_gen hop_resolve.
From mathcomp Require Import word_ssrZ word reals.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

#[local] Arguments smtcr.SMTCR_game : simpl never.
Local Opaque smtcr.SMTCR_game.
Local Opaque slh_sample_keys slh_secret_schedule slh_model_root slh_model_sign
  slh_filtered_game R_slh_tcr slh_gen_body slh_tcr_gen slh_sign_body
  slh_filtered_check slh_tcr_check.

Lemma slh_hybrid_true (hop : slh_tcr_hop) (K : slh_filter) :
  slh_hybrid hop K true = K.
Proof.
rewrite /slh_hybrid.
apply: boolp.funext => keys.
apply: boolp.funext => pk.
apply: boolp.funext => cm.
apply: boolp.funext => sg.
by rewrite orTb andbT.
Qed.

Lemma slh_hybrid_false (hop : slh_tcr_hop) (K : slh_filter) keys pk cm sg :
  slh_hybrid hop K false keys pk cm sg =
  K keys pk cm sg && ~~ isSome (hop_wit hop keys pk cm sg).
Proof. by rewrite /slh_hybrid orFb. Qed.

Local Opaque slh_hybrid.

Lemma R_slh_tcr_perfect (hop : slh_tcr_hop) (hok : slh_tcr_hop_ok hop)
    (hedged : bool) (q_s : nat) (K : slh_filter) (bit : bool) :
  perfect slh_interface
    (slh_filtered_game hedged q_s (slh_hybrid hop K bit))
    (R_slh_tcr hop hok hedged q_s K ∘
      smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (slh_hop_inv hop)).
- cbv beta delta [slh_hop_inv].
  ssprove_invariant.
  cbv beta delta [slh_hop_rel].
  by [].
move=> id S T x hin.
rewrite resolve_link.
rewrite /slh_interface in hin.
fmap_invert hin.
- case: x.
  exact: (slh_hop_gen_sim hop hok hedged q_s K bit).
- have hs := slh_hop_sign_sim hop hok hedged q_s K x
    (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit).
  apply: (rhl_eq_l _ _ _ _ _ (slh_sign_resolve hedged q_s (slh_hybrid hop K bit) x)).
  exact: (rhl_eq_l _ _ _ _ _ (esym (slh_sign_resolve hedged q_s K x)) hs).
- exact: (slh_hop_check_sim hop hok hedged q_s K bit x).
Qed.

Lemma slh_hop_advantage (hop : slh_tcr_hop) (hok : slh_tcr_hop_ok hop)
    (hedged : bool) (q_s : nat) (K : slh_filter)
    (A : adversary slh_interface) :
  Adv (slh_filtered_game hedged q_s K)
    (slh_filtered_game hedged q_s (slh_hybrid hop K false)) A =
  AdvOf (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop))
    (A ∘ R_slh_tcr hop hok hedged q_s K).
Proof.
have e : slh_filtered_game hedged q_s K =
    slh_filtered_game hedged q_s (slh_hybrid hop K true) :=
  f_equal (slh_filtered_game hedged q_s) (esym (slh_hybrid_true hop K)).
rewrite e.
rewrite (Adv_perfect_l (R_slh_tcr_perfect hop hok hedged q_s K true)).
rewrite (Adv_perfect_r (R_slh_tcr_perfect hop hok hedged q_s K false)).
exact: Adv_reduction.
Qed.
