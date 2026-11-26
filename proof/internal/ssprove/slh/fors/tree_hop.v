(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.tree_hop

    The union tree-class hop (q4). The class is the union of the XMSS tree
    class and the FORS inner-node class: type 2, and type 3 with a positive
    height. The universe is the XMSS forest of the virtual hypertree followed
    by the FORS forest, and the witness of an accepted forgery is the first
    inconsistent node, either of the hypertree or of the FORS tree. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.fors bridge.model bridge.table games fors.classes wots.classes
  wots.universe fors.leaf_hop fors.parse fors.roots fors.universe fors.nodes fors.xmss_universe.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  th_form filter hop.
From Stdlib Require Import BinInt Lia.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_fors_instance_count.

(** The honest call of the inner node of height [h] and index [p]. *)
Definition slh_fors_inner_call pp keys a (hp : nat * nat) : tcr_call :=
  hcall_trace (shrincs_slh_fors_address a hp.1 hp.2)
    [:: slh_fors_node_val pp keys a hp.1.-1 hp.2.*2;
        slh_fors_node_val pp keys a hp.1.-1 hp.2.*2.+1].

Lemma slh_fors_inner_tree_class t :
  slh_fors_inner_class t -> slh_tree_class t.
Proof. by rewrite /slh_fors_inner_class /slh_tree_class => ->; rewrite orbT. Qed.

Lemma slh_fors_node_trace_tree pp keys a H :
  (Z.of_nat H < wbase U32)%Z ->
  forall i,
  class_calls slh_tree_class (slh_fors_node_trace pp keys a H i) =
  [seq slh_fors_inner_call pp keys a hp | hp <- slh_node_ids H i].
Proof.
elim: H => [|H ih] hb i.
- rewrite /class_calls /=.
  have -> : slh_tree_class (slh_th_tweak (shrincs_slh_fors_address a 0 i)) =
    false by [].
  by [].
- have hb' : (Z.of_nat H < wbase U32)%Z.
  { apply: Z.le_lt_trans _ hb.
    rewrite Znat.Nat2Z.inj_succ.
    lia. }
  cbn [slh_fors_node_trace slh_node_ids].
  have e1 := ih hb' i.*2.
  have e2 := ih hb' i.*2.+1.
  rewrite /class_calls in e1 e2 |- *.
  rewrite !filter_cat !map_cat e1 e2.
  have hc : slh_tree_class (slh_th_tweak (shrincs_slh_fors_address a H.+1 i)).
  { apply: slh_fors_inner_tree_class.
    exact: (slh_fors_inner_tweak_class a H.+1 i (ltn0Sn H) hb). }
  by rewrite /= hc.
Qed.

(** The inner calls of the ten trees of one instance. *)
Definition slh_fors_inst_inner pp keys a : seq tcr_call :=
  flatten [seq [seq slh_fors_inner_call pp keys a hp
                  | hp <- slh_node_ids slh_fors_height j]
    | j <- iota 0 slh_fors_count].

Lemma slh_fors_nodes_tree pp keys a H n :
  (Z.of_nat H < wbase U32)%Z ->
  class_calls slh_tree_class
    (flatten [seq slh_fors_node_trace pp keys a H j | j <- iota 0 n]) =
  flatten [seq [seq slh_fors_inner_call pp keys a hp | hp <- slh_node_ids H j]
    | j <- iota 0 n].
Proof.
move=> hb.
elim: (iota 0 n) => [|j js ih] //=.
have h1 := slh_fors_node_trace_tree pp keys a H hb j.
rewrite /class_calls in h1 ih |- *.
by rewrite filter_cat h1 ih.
Qed.

Lemma slh_fors_height_wb : (Z.of_nat slh_fors_height < wbase U32)%Z.
Proof. by apply/Z.ltb_lt. Qed.

(** The trees stay folded from here on: no step may reduce them. *)
Local Opaque slh_node_ids slh_fors_node_trace.

Lemma slh_fors_inst_trace_tree pp keys a :
  class_calls slh_tree_class (slh_fors_inst_trace pp keys a) =
  slh_fors_inst_inner pp keys a.
Proof.
have h := slh_fors_nodes_tree pp keys a slh_fors_height slh_fors_count
  slh_fors_height_wb.
rewrite /class_calls in h.
have hr : [seq c <- [:: slh_fors_roots_call pp keys a] | slh_tree_class c.1] =
  [::] by rewrite /= (_ : slh_tree_class (slh_fors_roots_call pp keys a).1 = false).
rewrite /slh_fors_inst_trace /class_calls filter_cat h hr cats0.
by rewrite /slh_fors_inst_inner.
Qed.

Lemma slh_fors_forest_inner pp keys (l : seq nat) :
  class_calls slh_tree_class
    (flatten [seq slh_fors_inst_trace pp keys (slh_fors_inst n) | n <- l]) =
  flatten [seq slh_fors_inst_inner pp keys (slh_fors_inst n) | n <- l].
Proof.
elim: l => [|n l ih]; first by [].
cbn [map flatten].
have h1 := slh_fors_inst_trace_tree pp keys (slh_fors_inst n).
rewrite /class_calls in h1 ih |- *.
by rewrite filter_cat h1 ih.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The XMSS trees of the forest *)

Local Opaque slh_xmss_node_trace.

Definition slh_xmss_forest_inner pp keys : seq tcr_call :=
  flatten [seq [seq slh_xmss_inner_call pp keys (lt.1, lt.2, 0) hp
                  | hp <- slh_node_ids slh_xmss_height 0]
    | lt <- slh_xmss_trees].

Lemma slh_xmss_forest_tree pp keys (l : seq (nat * nat)) :
  class_calls slh_tree_class
    (flatten [seq slh_xmss_node_trace pp keys (lt.1, lt.2, 0) slh_xmss_height 0
      | lt <- l]) =
  flatten [seq [seq slh_xmss_inner_call pp keys (lt.1, lt.2, 0) hp
                  | hp <- slh_node_ids slh_xmss_height 0]
    | lt <- l].
Proof.
elim: l => [|lt l ih]; first by [].
cbn [map flatten].
have h1 := slh_xmss_node_trace_tree pp keys (lt.1, lt.2, 0) slh_xmss_height 0.
rewrite /class_calls in h1 ih |- *.
by rewrite filter_cat h1 ih.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The union universe *)

Local Opaque slh_xmss_trees.

Definition slh_fors_forest_targets pp keys : seq tcr_call :=
  flatten [seq slh_fors_inst_inner pp keys (slh_fors_inst n)
    | n <- iota 0 slh_fors_instance_count].

Lemma slh_xmss_forest_trace_tree pp keys :
  class_calls slh_tree_class (slh_xmss_forest_trace pp keys) =
  slh_xmss_forest_inner pp keys.
Proof. exact: slh_xmss_forest_tree pp keys slh_xmss_trees. Qed.

Lemma slh_fors_forest_trace_tree pp keys :
  class_calls slh_tree_class (slh_fors_forest_trace pp keys) =
  slh_fors_forest_targets pp keys.
Proof.
exact: slh_fors_forest_inner pp keys (iota 0 slh_fors_instance_count).
Qed.

Local Opaque slh_xmss_forest_trace slh_fors_forest_trace slh_xmss_forest_inner
  slh_fors_forest_targets.

Definition slh_tree_calls pp keys : seq tcr_call :=
  slh_xmss_forest_trace pp keys ++ slh_fors_forest_trace pp keys.

Definition slh_tree_targets pp keys : seq tcr_call :=
  class_calls slh_tree_class (slh_tree_calls pp keys).

Lemma slh_class_calls_cat cls (a b : seq tcr_call) :
  class_calls cls (a ++ b) = class_calls cls a ++ class_calls cls b.
Proof. by rewrite /class_calls filter_cat. Qed.

Lemma slh_tree_targets_cat pp keys :
  slh_tree_targets pp keys =
  class_calls slh_tree_class (slh_xmss_forest_trace pp keys) ++
  class_calls slh_tree_class (slh_fors_forest_trace pp keys).
Proof. exact: slh_class_calls_cat. Qed.

(** The universe program: the XMSS forest, then the FORS forest. *)
Definition slh_tree_prog (cls : tweak -> bool) keys : raw_code 'unit :=
  _ ← slh_xmss_forest_prog cls keys ;;
  slh_fors_forest_prog cls keys.

Lemma kprog_slh_tree cls p keys :
  kprog cls p (slh_tree_prog cls keys) (fun _ => tt)
    (fun pp => slh_tree_calls pp keys).
Proof.
have h1 := kprog_slh_xmss_forest cls p keys.
have h2 := kprog_slh_fors_forest cls p keys.
exact: (@kprog_bind cls p _ _ _ (fun _ => slh_fors_forest_prog cls keys) _ _
  (fun _ _ => tt) (fun _ pp => slh_fors_forest_trace pp keys) h1
  (fun _ => h2)).
Qed.

Lemma slh_tree_prog_valid cls (L : Locations) keys :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (slh_tree_prog cls keys).
Proof.
rewrite /slh_tree_prog.
eapply valid_bind.
- exact: slh_xmss_forest_prog_valid.
- move=> _; exact: slh_fors_forest_prog_valid.
Qed.
