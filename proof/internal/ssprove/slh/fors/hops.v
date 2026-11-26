(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.hops

    The FORS hops of the stateless endpoint, for an arbitrary terminal
    filter [K]. The first removes forgeries whose FORS leaf secret differs
    from the honest one yet has the honest leaf image (q7); the second
    removes those whose recovered root list differs from the honest one yet
    compresses to the same value (q5). Each costs the advantage against the
    static target-collision game of its class. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params games fors.classes
  wots.universe wots.classes fors.leaf_hop fors.roots_hop fors.tree_fresh
  fors.tree_hop_ok.
From Shrincs.internal.ssprove.slh.sampling Require Import filter hop hop_perfect.

Import PackageNotation.
#[local] Open Scope package_scope.

Local Opaque slh_fors_instance_count slh_tree_budget.

Theorem slh_fors_leaf_hop_advantage (hedged : bool) (q_s : nat) (K : slh_filter)
    (A : adversary slh_interface) :
  Adv (slh_filtered_game hedged q_s K)
    (slh_filtered_game hedged q_s (slh_hybrid slh_fors_leaf_hop K false)) A =
  AdvOf (smtcr.SMTCR_game shrincs_thf slh_fors_leaf_class
    (slh_fors_instance_count * slh_fors_span))
    (A ∘ R_slh_tcr slh_fors_leaf_hop slh_fors_leaf_hop_ok hedged q_s K).
Proof.
exact: (slh_hop_advantage slh_fors_leaf_hop slh_fors_leaf_hop_ok hedged q_s K A).
Qed.

Theorem slh_fors_roots_hop_advantage (hedged : bool) (q_s : nat)
    (K : slh_filter) (A : adversary slh_interface) :
  Adv (slh_filtered_game hedged q_s K)
    (slh_filtered_game hedged q_s (slh_hybrid slh_fors_roots_hop K false)) A =
  AdvOf (smtcr.SMTCR_game shrincs_thf slh_fors_roots_class
    slh_fors_instance_count)
    (A ∘ R_slh_tcr slh_fors_roots_hop slh_fors_roots_hop_ok hedged q_s K).
Proof.
exact: (slh_hop_advantage slh_fors_roots_hop slh_fors_roots_hop_ok hedged q_s K A).
Qed.

(** The union tree hop: removes forgeries whose first inconsistent node is a
    collision at an inner node of an XMSS or a FORS tree (q4). *)
Theorem slh_tree_hop_advantage (hedged : bool) (q_s : nat) (K : slh_filter)
    (A : adversary slh_interface) :
  Adv (slh_filtered_game hedged q_s K)
    (slh_filtered_game hedged q_s (slh_hybrid slh_tree_hop K false)) A =
  AdvOf (smtcr.SMTCR_game shrincs_thf slh_tree_class (hop_p slh_tree_hop))
    (A ∘ R_slh_tcr slh_tree_hop slh_tree_hop_ok hedged q_s K).
Proof.
exact: (slh_hop_advantage slh_tree_hop slh_tree_hop_ok hedged q_s K A).
Qed.

(** Bounds on the target counts: the FORS instances (the targets of [q5])
    number at most [2 ^ 45], and the FORS leaves at most
    [2 ^ 46 * (10 * 2 ^ 13)]. *)
Lemma slh_fors_instance_count_le : slh_fors_instance_count <= 2 ^ 45.
Proof.
rewrite slh_fors_instance_count_eq -expnD.
by apply: leq_pexp2l.
Qed.

Lemma slh_fors_leaf_budget_le :
  slh_fors_instance_count * slh_fors_span <= 2 ^ 46 * (10 * 2 ^ 13).
Proof.
apply: leq_mul.
- apply: leq_trans slh_fors_instance_count_le _.
  by apply: leq_pexp2l.
- by rewrite /slh_fors_span /slh_fors_count /slh_fors_height.
Qed.
