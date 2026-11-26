(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.real_split

    The real world of the stateless ladder. From the filter that accepts every
    forgery, the compression hop [q6] and the union tree hop [q4] are paid
    once each; the classifier then splits the remaining forgeries exactly
    into the WOTS case, whose success is the entry of the hybrid ladder of the
    WOTS branch, and the FORS case, bounded by [fors.branch_bound]. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  toolkit.relational_rules.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import params games bridge.model
  bridge.table fors.classes wots.classes wots.pk_hop fors.cover
  fors.cover_ideal fors.filtered_pr fors.leaf_hop fors.roots_hop
  fors.tree_hop fors.tree_hop_ok fors.sim fors.sim_reduction
  fors.branch fors.branch_accept fors.branch_bound.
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

(** The filter that accepts every forgery. *)
Definition slh_k0 : slh_filter := fun _ _ _ _ => true.

Lemma slh_chain_split (R : numDomainType) (P0 P1 P2 Pw Pf A6 A4 F : R) :
  P0 <= P1 + A6 -> P1 <= P2 + A4 -> P2 = Pw + Pf -> Pf <= F ->
  P0 <= A6 + (A4 + (Pw + F)).
Proof.
move=> h6 h4 hs hf.
apply: le_trans h6 _.
rewrite addrC lerD2l.
apply: le_trans h4 _.
rewrite addrC lerD2l hs lerD2l.
exact: hf.
Qed.

Arguments slh_chain_split {R P0 P1 P2 Pw Pf A6 A4 F}.

Local Opaque slh_filtered_game slh_cover_game R_slh_tcr slh_itsr_reduction
  slh_canonical_forger.

(** The stateless ladder after [q6], [q4] and the exact split [S1]: the
    success against the stateless endpoint is at most [q6] + [q4] + the success
    in the WOTS case + the bound of the FORS branch. *)
Theorem slh_real_split hedged q_s LA c vc :
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_game hedged q_s slh_k0)%sep true <=
  AdvOf (smtcr.SMTCR_game shrincs_thf (hop_cls pk_hop) (hop_p pk_hop))
    (slh_canonical_forger LA c vc ∘
      R_slh_tcr pk_hop pk_hop_ok hedged q_s slh_k0)%sep +
  (AdvOf (smtcr.SMTCR_game shrincs_thf (hop_cls slh_tree_hop)
      (hop_p slh_tree_hop))
    (slh_canonical_forger LA c vc ∘
      R_slh_tcr slh_tree_hop slh_tree_hop_ok hedged q_s
        (slh_hybrid pk_hop slh_k0 false))%sep +
  (Pr' (slh_canonical_forger LA c vc ∘
      slh_filtered_game hedged q_s (slh_and slh_k1 slh_wots_case))%sep true +
  (AdvOf (smtcr.SMTCR_game shrincs_thf (hop_cls slh_fors_roots_hop)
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
      slh_itsr_reduction (slh_accept slh_k_fors) hedged q_s)%sep +
  (dspr.AdvOf (shrincs_fors_dspr_game slh_fors_secret_count)
    (slh_R_fors_dspr hedged q_s LA c vc) +
  3 * AdvOf (smtcr.SMTCR_game shrincs_thf slh_fors_leaf_class
    slh_fors_secret_count)
    (slh_R_fors_open_tcr hedged q_s LA c vc))))))).
Proof.
have h6 := slh_hop_pr_le pk_hop pk_hop_ok hedged q_s LA c vc slh_k0.
have h4 := slh_hop_pr_le slh_tree_hop slh_tree_hop_ok hedged q_s LA c vc
  (slh_hybrid pk_hop slh_k0 false).
have hs := slh_split_wots hedged q_s LA c vc slh_k1.
have hf := slh_fors_branch_final hedged q_s LA c vc.
exact: (slh_chain_split h6 h4 hs hf).
Qed.
