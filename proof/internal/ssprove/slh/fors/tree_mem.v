(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.tree_mem

    The honest call of a tree-class collision of the hypertree is a committed
    target of the union tree hop. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss model.hypertree bridge.table games
  wots.classes wots.schedule wots.universe hypertree.layer hypertree.classify
  hypertree.forgery fors.nodes fors.xmss_universe fors.tree_hop fors.tree_case.
From Shrincs.internal.ssprove.slh.sampling Require Import th_form kprog.

#[local] Open Scope nat_scope.

Lemma slh_xmss_trees_in l t :
  l < slh_layer_count -> t < slh_layer_trees l -> (l, t) \in slh_xmss_trees.
Proof.
move=> hl ht.
rewrite /slh_xmss_trees.
apply/flatten_mapP; exists l.
- by rewrite mem_iota add0n leq0n hl.
- apply/mapP; exists t => //.
  by rewrite mem_iota add0n leq0n ht.
Qed.

Lemma slh_xmss_inner_in pp keys l t k h p :
  l < slh_layer_count -> t < slh_layer_trees l ->
  0 < h <= slh_xmss_height -> p %/ 2 ^ (slh_xmss_height - h) = 0 ->
  hcall_trace (shrincs_slh_xmss_address (l, t, k) h p)
    [:: shrincs_slh_xmss_node shrincs_slh_table pp keys (l, t, k) h.-1 p.*2;
        shrincs_slh_xmss_node shrincs_slh_table pp keys (l, t, k) h.-1 p.*2.+1]
  \in slh_xmss_forest_inner pp keys.
Proof.
move=> hl ht hh hp.
rewrite /slh_xmss_forest_inner.
apply/flatten_mapP; exists (l, t).
- exact: slh_xmss_trees_in.
- apply/mapP; exists (h, p) => //.
  rewrite slh_node_ids_mem hh /=.
  by rewrite hp eqxx.
Qed.
