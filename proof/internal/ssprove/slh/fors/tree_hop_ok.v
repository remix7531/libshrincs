(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.tree_hop_ok

    The union tree-class hop (q4) as an instance of the generic target
    collision hop. Its witness is computed from the forgery by
    [fors.tree_wit]: the first inconsistent call of the hypertree
    classification at a tree-class address, or, when the hypertree is
    consistent, the first inconsistent inner node of a FORS tree of the forged
    signature. Every witness is a collision at a committed target by
    construction of its checks. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table games fors.classes wots.classes wots.schedule wots.universe
  fors.leaf_hop fors.universe fors.nodes fors.xmss_universe fors.tree_hop
  fors.tree_fresh fors.tree_wit.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  th_form filter hop.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import Lia.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(* ------------------------------------------------------------------ *)
(** ** The public cap of the tree hop (q4)

    The hop draws its targets from a universe of at most
    [2 ^ 46 * 10 * 2 * 2 ^ 13] inner nodes. Its universe program is proved
    for every cap, so the cap is the public one and only the target count is
    bounded. *)
Lemma slh_layer_trees_le l : slh_layer_trees l <= 2 ^ 36.
Proof.
rewrite /slh_layer_trees.
apply: leq_pexp2l => //.
by rewrite /slh_xmss_height /slh_layer_count; case: l => [|[|[|[|[|l]]]]].
Qed.

Lemma slh_xmss_trees_size_le : size slh_xmss_trees <= 5 * 2 ^ 36.
Proof.
rewrite /slh_xmss_trees size_flatten /shape -map_comp.
have h : forall s : seq nat,
    sumn [seq slh_layer_trees l | l <- s] <= size s * 2 ^ 36.
{ elim=> [|x s ih] //=.
  rewrite mulSn.
  exact: leq_add (slh_layer_trees_le x) ih. }
have e : [seq (size \o (fun l =>
      [seq (l, t) | t <- iota 0 (slh_layer_trees l)])) i
    | i <- iota 0 slh_layer_count] =
    [seq slh_layer_trees l | l <- iota 0 slh_layer_count].
{ apply: eq_map => l /=.
  by rewrite size_map size_iota. }
rewrite e.
exact: (h (iota 0 slh_layer_count)).
Qed.

(** The budget arithmetic, over abstract powers: [a = x * y] stands for
    [2 ^ 45 = 2 ^ 36 * 2 ^ 9] and [z] for [2 ^ 13]. *)
Lemma slh_tree_budget_gen (T I a x y z c : nat) :
  a = x * y -> T <= 5 * x -> I = a -> 0 < y -> 0 < z -> 1 < c ->
  T * (y - 1) + I * (c * (z - 1)) <= (2 * a) * c * 2 * z.
Proof.
move=> ha hT hI hy hz hc.
have h1 : T * (y - 1) <= 5 * a.
{ rewrite ha mulnA.
  apply: leq_trans (leq_mul hT (leq_subr 1 y)) _.
  exact: leqnn. }
have h2 : I * (c * (z - 1)) <= a * (c * z).
{ rewrite hI.
  by apply: leq_mul => //; apply: leq_mul => //; apply: leq_subr. }
apply: leq_trans (leq_add h1 h2) _.
have hw := leq_trans hc (leq_pmulr c hz).
have -> : 2 * a * c * 2 * z = 4 * a * (c * z) by ring.
move: hw; generalize (c * z) => w hw.
have h3 := leq_mul (leqnn a) hw.
rewrite -[4 * a * w]mulnA.
rewrite !mulnE !addnE in h3 |- *.
apply/leP.
move/leP: h3 => h3.
lia.
Qed.

Lemma slh_tree_budget_le :
  slh_tree_budget <= 2 ^ 46 * 10 * 2 * 2 ^ 13.
Proof.
have e45 : 2 ^ 45 = 2 ^ 36 * 2 ^ slh_xmss_height := expnD 2 36 9.
have e46 : 2 ^ 46 = 2 * 2 ^ 45 := expnS 2 45.
have hi : slh_fors_instance_count = 2 ^ 45.
{ rewrite slh_fors_instance_count_eq e45.
  reflexivity. }
rewrite /slh_tree_budget /slh_xmss_inner_total /slh_fors_inner_total hi e46.
have hy : 0 < 2 ^ slh_xmss_height by rewrite expn_gt0.
have hz : 0 < 2 ^ slh_fors_height by rewrite expn_gt0.
have hc : 1 < slh_fors_count by [].
have hg := slh_tree_budget_gen (size slh_xmss_trees) (2 ^ 45) (2 ^ 45)
  (2 ^ 36) (2 ^ slh_xmss_height) (2 ^ slh_fors_height) slh_fors_count e45
  slh_xmss_trees_size_le (@erefl nat (2 ^ 45)) hy hz hc.
have hcn : slh_fors_count = 10 := erefl.
have hh : 2 ^ slh_fors_height = 2 ^ 13 := erefl.
rewrite hcn hh in hg.
rewrite hcn hh.
exact: hg.
Qed.

Local Opaque slh_fors_instance_count slh_tree_calls slh_tree_prog.

Definition slh_tree_hop : slh_tcr_hop :=
  {| hop_cls := slh_tree_class;
     hop_p := 2 ^ 46 * 10 * 2 * 2 ^ 13;
     hop_pin := slh_wots_hash_tweak (0, 0, 0) 0 0;
     hop_calls := slh_tree_calls;
     hop_univ := fun keys => slh_tree_prog slh_tree_class keys;
     hop_wit := slh_tree_wit |}.

Lemma slh_tree_hop_targets pp keys :
  hop_targets slh_tree_hop pp keys = slh_tree_targets pp keys.
Proof. by []. Qed.

Lemma slh_tree_targets_eq pp keys :
  slh_tree_targets pp keys =
  slh_xmss_forest_inner pp keys ++ slh_fors_forest_targets pp keys.
Proof.
exact: (etrans (slh_tree_targets_cat pp keys)
  (f_equal2 cat (slh_xmss_forest_trace_tree pp keys)
    (slh_fors_forest_trace_tree pp keys))).
Qed.

Lemma slh_tree_targets_size_budget pp keys :
  size (slh_tree_targets pp keys) = slh_tree_budget.
Proof.
exact: (etrans (f_equal size (slh_tree_targets_eq pp keys))
  (slh_tree_targets_size pp keys)).
Qed.

Lemma slh_tree_hop_pin : ~~ slh_tree_class (slh_wots_hash_tweak (0, 0, 0) 0 0).
Proof.
exact: slh_wots_hash_class_not_tree _ (slh_wots_hash_tweak_class _ _ _).
Qed.

Lemma slh_tree_hop_ok : slh_tcr_hop_ok slh_tree_hop.
Proof.
split.
- move=> L keys.
  exact: (slh_tree_prog_valid slh_tree_class L keys).
- move=> keys.
  exact: (kprog_slh_tree slh_tree_class (2 ^ 46 * 10 * 2 * 2 ^ 13) keys).
- exact: slh_tree_hop_pin.
- move=> pp keys.
  rewrite slh_tree_hop_targets slh_tree_targets_eq.
  exact: slh_tree_targets_fresh.
- move=> pp keys.
  rewrite slh_tree_hop_targets slh_tree_targets_size_budget.
  exact: slh_tree_budget_le.
- move=> keys pk cm sg j m _ _ _ hw.
  rewrite slh_tree_hop_targets.
  exact: (slh_tree_wit_sound keys pk cm sg j m hw).
Qed.
