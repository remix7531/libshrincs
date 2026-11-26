(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.xmss_universe

    The XMSS trees of the virtual hypertree as a known-answer program: every
    leaf is the WOTS public key of its key pair, computed by the program of
    [wots.universe], and every inner node is one hash call. The tree-class
    calls of the program are the inner nodes of the trees. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.xmss bridge.model bridge.table games wots.classes
  wots.schedule wots.universe wots.pk_hop fors.nodes.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  th_form filter hop.
From Stdlib Require Import BinInt Lia.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

#[local] Arguments smtcr.SMTCR_game : simpl never.
Local Opaque smtcr.SMTCR_game.

Definition slh_xmss_node_val (pp : bytes 16) (keys : shrincs_slh_secret_table)
    (a : shrincs_slh_coord) (h i : nat) : bytes 16 :=
  shrincs_slh_xmss_node shrincs_slh_table pp keys a h i.

Lemma slh_xmss_tag a h i : slh_hash_tag (shrincs_slh_xmss_address a h i).
Proof. by []. Qed.

Lemma slh_xmss_leaf_val pp keys a i :
  slh_xmss_node_val pp keys a 0 i = leaf_val pp (a.1.1, a.1.2, i) keys.
Proof.
rewrite /slh_xmss_node_val /leaf_val.
rewrite -(@ends_val_eq pp (a.1.1, a.1.2, i) keys).
by [].
Qed.

Lemma slh_xmss_node_valS pp keys a h i :
  slh_xmss_node_val pp keys a h.+1 i =
  shrincs_slh_sha256_hash pp (shrincs_slh_xmss_address a h.+1 i)
    [:: slh_xmss_node_val pp keys a h i.*2;
        slh_xmss_node_val pp keys a h i.*2.+1].
Proof. by []. Qed.

(** The trees of the layers: pairs of layer and tree number. *)
Definition slh_xmss_trees : seq (nat * nat) :=
  flatten [seq [seq (l, t) | t <- iota 0 (slh_layer_trees l)]
    | l <- iota 0 slh_layer_count].

Section Tree.
Context (cls : tweak -> bool) (p : nat).

Fixpoint slh_xmss_node_prog (keys : shrincs_slh_secret_table)
    (a : shrincs_slh_coord) (h : nat) : nat -> raw_code (bytes 16) :=
  match h with
  | 0 => fun i => leaf_prog cls (a.1.1, a.1.2, i) keys
  | h'.+1 => fun i =>
      l ← slh_xmss_node_prog keys a h' i.*2 ;;
      r ← slh_xmss_node_prog keys a h' i.*2.+1 ;;
      hcall cls (shrincs_slh_xmss_address a h'.+1 i) [:: l; r]
  end.

Fixpoint slh_xmss_node_trace (pp : bytes 16)
    (keys : shrincs_slh_secret_table) (a : shrincs_slh_coord) (h : nat) :
    nat -> seq tcr_call :=
  match h with
  | 0 => fun i => leaf_trace pp (a.1.1, a.1.2, i) keys
  | h'.+1 => fun i =>
      slh_xmss_node_trace pp keys a h' i.*2 ++
      slh_xmss_node_trace pp keys a h' i.*2.+1 ++
      [:: hcall_trace (shrincs_slh_xmss_address a h'.+1 i)
            [:: slh_xmss_node_val pp keys a h' i.*2;
                slh_xmss_node_val pp keys a h' i.*2.+1]]
  end.

Lemma kprog_slh_xmss_node keys a h :
  forall i,
  kprog cls p (slh_xmss_node_prog keys a h i)
    (fun pp => slh_xmss_node_val pp keys a h i)
    (fun pp => slh_xmss_node_trace pp keys a h i).
Proof.
elim: h => [|h ih] i.
- apply: kprog_conv (kprog_leaf cls p (a.1.1, a.1.2, i) keys).
  + by move=> pp; rewrite slh_xmss_leaf_val.
  + by move=> pp.
- have hb := @kprog_bind cls p _ _ _ _ _ _ _ _ (ih i.*2)
    (fun l => @kprog_bind cls p _ _ _ _ _ _ _ _ (ih i.*2.+1)
      (fun r => kprog_hcall cls p (shrincs_slh_xmss_address a h.+1 i)
        [:: l; r] (slh_xmss_tag a h.+1 i))).
  apply: kprog_conv hb.
  + by move=> pp.
  + by move=> pp; cbn [slh_xmss_node_trace]; rewrite catA.
Qed.

(* ------------------------------------------------------------------ *)
(** ** All trees of the virtual hypertree *)

Definition slh_xmss_forest_prog keys : raw_code 'unit :=
  _ ← mapM (fun lt => slh_xmss_node_prog keys (lt.1, lt.2, 0) slh_xmss_height 0)
    slh_xmss_trees ;;
  ret tt.

Definition slh_xmss_forest_trace pp keys : seq tcr_call :=
  flatten [seq slh_xmss_node_trace pp keys (lt.1, lt.2, 0) slh_xmss_height 0
    | lt <- slh_xmss_trees].

Lemma kprog_slh_xmss_forest keys :
  kprog cls p (slh_xmss_forest_prog keys) (fun _ => tt)
    (fun pp => slh_xmss_forest_trace pp keys).
Proof.
rewrite /slh_xmss_forest_prog.
have hm := kprog_mapM cls p
  (fun lt => slh_xmss_node_prog keys (lt.1, lt.2, 0) slh_xmss_height 0)
  (fun lt pp => slh_xmss_node_val pp keys (lt.1, lt.2, 0) slh_xmss_height 0)
  (fun lt pp => slh_xmss_node_trace pp keys (lt.1, lt.2, 0) slh_xmss_height 0)
  slh_xmss_trees
  (fun lt => kprog_slh_xmss_node keys (lt.1, lt.2, 0) slh_xmss_height 0).
have hb := @kprog_bind cls p _ _ _ (fun _ => ret tt) _ _ (fun _ _ => tt)
  (fun _ _ => [::]) hm (fun _ => kprog_ret cls p tt).
apply: kprog_conv hb.
- by [].
- by move=> pp; rewrite /slh_xmss_forest_trace cats0.
Qed.

End Tree.

(* ------------------------------------------------------------------ *)
(** ** Validity *)

Section Valid.
Context (cls : tweak -> bool) (L : Locations).

Lemma slh_leaf_prog_valid a keys :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (leaf_prog cls a keys).
Proof.
rewrite /leaf_prog /ends_prog.
eapply valid_bind.
- apply: mapM_valid => i.
  exact: chain_prog_valid.
- move=> ends; exact: hcall_valid.
Qed.

Lemma slh_xmss_node_prog_valid keys a h :
  forall i,
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (slh_xmss_node_prog cls keys a h i).
Proof.
elim: h => [|h ih] i.
- exact: slh_leaf_prog_valid.
- eapply valid_bind; first exact: ih.
  move=> l; eapply valid_bind; first exact: ih.
  move=> r; exact: hcall_valid.
Qed.

Lemma slh_xmss_forest_prog_valid keys :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (slh_xmss_forest_prog cls keys).
Proof.
rewrite /slh_xmss_forest_prog.
eapply valid_bind.
- apply: mapM_valid => lt.
  exact: slh_xmss_node_prog_valid.
- move=> _; exact: valid_ret.
Qed.

End Valid.

(* ------------------------------------------------------------------ *)
(** ** The tree class selects the inner nodes *)

Definition slh_xmss_inner_call pp keys a (hp : nat * nat) : tcr_call :=
  hcall_trace (shrincs_slh_xmss_address a hp.1 hp.2)
    [:: slh_xmss_node_val pp keys a hp.1.-1 hp.2.*2;
        slh_xmss_node_val pp keys a hp.1.-1 hp.2.*2.+1].

Lemma slh_leaf_trace_not_tree pp a keys :
  class_calls slh_tree_class (leaf_trace pp a keys) = [::].
Proof.
rewrite /leaf_trace /class_calls filter_cat.
have h1 : [seq c <- ends_trace pp a keys | slh_tree_class c.1] = [::].
{ apply/eqP; rewrite -(negbK (_ == _)) -has_filter -all_predC.
  apply/allP => c hc.
  have := allP (ends_trace_class pp a keys) c hc.
  by move/slh_wots_hash_class_not_tree. }
have h2 : slh_tree_class (hcall_trace (shrincs_slh_wots_pk_address a)
  (ends_val pp a keys)).1 = false.
{ by apply/negbTE/slh_wots_pk_class_not_tree. }
by rewrite h1 /= h2.
Qed.

Lemma slh_xmss_node_trace_tree pp keys a H :
  forall i,
  class_calls slh_tree_class (slh_xmss_node_trace pp keys a H i) =
  [seq slh_xmss_inner_call pp keys a hp | hp <- slh_node_ids H i].
Proof.
elim: H => [|H ih] i.
- cbn [slh_xmss_node_trace slh_node_ids map].
  exact: slh_leaf_trace_not_tree.
- cbn [slh_xmss_node_trace slh_node_ids].
  have e1 := ih i.*2.
  have e2 := ih i.*2.+1.
  rewrite /class_calls in e1 e2 |- *.
  rewrite !filter_cat !map_cat e1 e2.
  have hc : slh_tree_class (slh_th_tweak (shrincs_slh_xmss_address a H.+1 i))
    by [].
  by rewrite /= hc.
Qed.
