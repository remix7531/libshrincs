(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.branch

    The stateless ladder in the real world. Starting from the filter that
    accepts every forgery, the compression hop [q6] and the union tree hop
    [q4] remove the forgeries whose first inconsistent call is a WOTS public
    key compression or a tree-node collision. What remains is split by the
    classifier into the WOTS case (a chain-step collision or preimage) and the
    rest, the FORS case. The FORS branch loses the root-compression event
    [q5], the leaf event [q7] and the ITSR-covered forgeries; the residual
    is the success of a forgery that is accepted by the final filter and not
    covered by the signed digests. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  toolkit.relational_rules.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import params games bridge.model
  bridge.table model.hypertree hypertree.layer hypertree.forgery wots.classes fors.classes
  wots.pk_hop wots.universe fors.coverage fors.cover fors.cover_ideal
  fors.cover_hop fors.filtered_itsr fors.filtered_pr fors.leaf_hop
  fors.roots_hop fors.tree_hop_ok fors.hops.
From Shrincs.internal.ssprove.slh.sampling Require Import filter hop
  hop_perfect tcr_service th_form.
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

(** One hop: the success loses at most the advantage of the reduction. *)
Theorem slh_hop_pr_le (hop : slh_tcr_hop) (hok : slh_tcr_hop_ok hop)
    hedged q_s LA c vc (K : slh_filter) :
  Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_game hedged q_s K)%sep true <=
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_game hedged q_s (slh_hybrid hop K false))%sep true +
  AdvOf (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop))
    (slh_canonical_forger LA c vc ∘ R_slh_tcr hop hok hedged q_s K)%sep.
Proof.
have h := slh_hop_advantage hop hok hedged q_s K
  (slh_canonical_forger LA c vc).
rewrite -h AdvE.
rewrite -lerBlDl.
exact: ler_norm.
Qed.

Lemma slh_add_chain (R : numDomainType) (P2 P3 P4 A5 A7 AI C : R) :
  P2 <= P3 + A5 -> P3 <= P4 + A7 -> P4 = AI + C ->
  P2 <= A5 + (A7 + (AI + C)).
Proof.
move=> h5 h7 e.
rewrite e in h7.
apply: (le_trans h5).
have h := lerD h7 (lexx A5).
apply: (le_trans h).
by rewrite addrC [_ + A7]addrC lexx.
Qed.

(** The classifier's WOTS case: a collision at a chain step or a preimage of
    a hidden chain value. *)
Definition slh_wots_case : slh_filter :=
  fun keys pk cm sg =>
    match shrincs_slh_forgery_case keys pk cm sg with
    | Some (CaseColl ad _ _) => slh_wots_hash_class (slh_th_tweak ad)
    | Some (CasePre _ _ _) => true
    | None => false
    end.

(** The filter after the compression hop [q6] and the union tree hop [q4]. *)
Definition slh_k1 : slh_filter :=
  slh_hybrid slh_tree_hop
    (slh_hybrid pk_hop (fun _ _ _ _ => true) false) false.

(** [S1]: the real-world split of the remaining forgeries. *)
Theorem slh_split_wots hedged q_s LA c vc (K1 : slh_filter) :
  Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_game hedged q_s K1)%sep true =
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_game hedged q_s (slh_and K1 slh_wots_case))%sep true +
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_game hedged q_s (slh_andn K1 slh_wots_case))%sep true.
Proof. exact: slh_filtered_split. Qed.

(** The filters of the FORS branch. *)
Definition slh_k2 (K1 : slh_filter) : slh_filter := slh_andn K1 slh_wots_case.
Abbreviation slh_k3 K1 := (slh_hybrid slh_fors_roots_hop (slh_k2 K1) false).
Abbreviation slh_k4 K1 := (slh_hybrid slh_fors_leaf_hop (slh_k3 K1) false).

Local Opaque slh_filtered_game slh_cover_game R_slh_tcr slh_itsr_reduction
  slh_canonical_forger.

(** The FORS branch: the roots event [q5], the leaf event [q7] and the ITSR
    advantage are paid; the residual is the success of a forgery accepted by
    the final filter and not covered by the signed digests. *)
Theorem slh_fors_branch_bound hedged q_s LA c vc (K1 : slh_filter) :
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_game hedged q_s (slh_k2 K1))%sep true <=
  AdvOf (smtcr.SMTCR_game shrincs_thf (hop_cls slh_fors_roots_hop)
    (hop_p slh_fors_roots_hop))
    (slh_canonical_forger LA c vc ∘
      R_slh_tcr slh_fors_roots_hop slh_fors_roots_hop_ok hedged q_s
        (slh_k2 K1))%sep +
  (AdvOf (smtcr.SMTCR_game shrincs_thf (hop_cls slh_fors_leaf_hop)
    (hop_p slh_fors_leaf_hop))
    (slh_canonical_forger LA c vc ∘
      R_slh_tcr slh_fors_leaf_hop slh_fors_leaf_hop_ok hedged q_s
        (slh_k3 K1))%sep +
  (AdvOf (shrincs_itsr_game q_s)
    (slh_canonical_forger LA c vc ∘
      slh_itsr_reduction (slh_accept (slh_k4 K1)) hedged q_s)%sep +
  Pr' (slh_canonical_forger LA c vc ∘
    slh_cover_game (slh_accept (slh_k4 K1)) hedged q_s
      (fun a w => a && ~~ w))%sep true)).
Proof.
have h5 := slh_hop_pr_le slh_fors_roots_hop slh_fors_roots_hop_ok hedged q_s
  LA c vc (slh_k2 K1).
have h7 := slh_hop_pr_le slh_fors_leaf_hop slh_fors_leaf_hop_ok hedged q_s
  LA c vc (slh_k3 K1).
have hI := slh_filtered_itsr_hop (slh_k4 K1) hedged q_s LA c vc.
exact: (slh_add_chain _ _ _ _ _ _ _ _ h5 h7 hI).
Qed.
