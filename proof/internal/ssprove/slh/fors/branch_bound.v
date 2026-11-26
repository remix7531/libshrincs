(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.branch_bound

    The FORS branch of the stateless ladder, down to hash primitives. After
    the compression hop [q6], the union tree hop [q4] and the classifier's
    FORS case, a forger loses at most the roots hop [q5], the leaf hop [q7],
    the ITSR advantage, the one-sided DSPR gap of the FORS leaf secrets and
    three times the target-collision advantage of the OpenPRE leaf game; each
    term appears once. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  toolkit.relational_rules.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import params games bridge.model
  bridge.table fors.classes wots.classes fors.cover fors.cover_ideal
  fors.filtered_itsr fors.leaf_hop fors.roots_hop fors.branch fors.sim
  fors.sim_reduction fors.branch_accept.
From Shrincs.internal.ssprove.slh.sampling Require Import filter hop.
From extructures Require Import fperm.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation GRing.Theory Num.Theory Order.Theory.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Lemma slh_add_chain4 (R : numDomainType) (P A5 A7 AI Z X : R) :
  P <= A5 + (A7 + (AI + Z)) -> Z <= X -> P <= A5 + (A7 + (AI + X)).
Proof.
move=> h hz.
apply: le_trans h _.
by rewrite !lerD2l.
Qed.

Lemma slh_sim_p_eq : sim_p = slh_fors_secret_count.
Proof. reflexivity. Qed.

Lemma slh_fors_dspr_game_eq :
  (fun b => dspr.DSPR_game sim_T shrincs_fors_dspr_encode slh_fors_leaf_class
    sim_p b) = shrincs_fors_dspr_game slh_fors_secret_count.
Proof. by rewrite /shrincs_fors_dspr_game /sim_p. Qed.

Arguments slh_add_chain4 {R P A5 A7 AI Z X}.

Local Opaque slh_filtered_game slh_cover_game R_slh_tcr slh_itsr_reduction
  slh_canonical_forger.

(** The FORS branch after [q6], [q4] and the FORS case. *)
Theorem slh_fors_branch_final hedged q_s LA c vc :
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_game hedged q_s (slh_k2 slh_k1))%sep true <=
  AdvOf (smtcr.SMTCR_game shrincs_thf (hop_cls slh_fors_roots_hop)
    (hop_p slh_fors_roots_hop))
    (slh_canonical_forger LA c vc ∘
      R_slh_tcr slh_fors_roots_hop slh_fors_roots_hop_ok hedged q_s
        (slh_k2 slh_k1))%sep +
  (AdvOf (smtcr.SMTCR_game shrincs_thf (hop_cls slh_fors_leaf_hop)
    (hop_p slh_fors_leaf_hop))
    (slh_canonical_forger LA c vc ∘
      R_slh_tcr slh_fors_leaf_hop slh_fors_leaf_hop_ok hedged q_s
        (slh_k3 slh_k1))%sep +
  (AdvOf (shrincs_itsr_game q_s)
    (slh_canonical_forger LA c vc ∘
      slh_itsr_reduction (slh_accept (slh_k4 slh_k1)) hedged q_s)%sep +
  (dspr.AdvOf (shrincs_fors_dspr_game slh_fors_secret_count)
    (slh_R_fors_dspr hedged q_s LA c vc) +
  3 * AdvOf (smtcr.SMTCR_game shrincs_thf slh_fors_leaf_class
    slh_fors_secret_count)
    (slh_R_fors_open_tcr hedged q_s LA c vc)))).
Proof.
have hb := slh_fors_branch_bound hedged q_s LA c vc slh_k1.
have ho := fors_open_pre_bound (slh_accept slh_k_fors) slh_acc_honest_fors
  hedged q_s LA c vc.
rewrite -slh_fors_dspr_game_eq -slh_sim_p_eq.
exact: (slh_add_chain4 hb ho).
Qed.
