(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.universe

    The FORS forest of the virtual hypertree as a known-answer program: the
    program computes every node of every tree by hash calls, so the honest
    tree values are the values of the program and the calls of a class are the
    targets of the hop of that class. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.fors bridge.model bridge.table games fors.classes wots.classes
  wots.universe fors.leaf_hop.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  th_form filter hop.
From Stdlib Require Import BinInt.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

#[local] Arguments smtcr.SMTCR_game : simpl never.
Local Opaque smtcr.SMTCR_game.
Local Opaque slh_fors_instance_count.

(** The honest node of a tree of the instance [a], at the literal hash. *)
Definition slh_fors_node_val (pp : bytes 16) (keys : shrincs_slh_secret_table)
    (a : shrincs_slh_coord) (h i : nat) : bytes 16 :=
  shrincs_slh_fors_node shrincs_slh_table pp keys a h i.

Lemma slh_fors_node_val0 pp keys a i :
  slh_fors_node_val pp keys a 0 i =
  shrincs_slh_sha256_hash pp (shrincs_slh_fors_address a 0 i)
    [:: slh_fors_secret keys a i].
Proof. by []. Qed.

Lemma slh_fors_node_valS pp keys a h i :
  slh_fors_node_val pp keys a h.+1 i =
  shrincs_slh_sha256_hash pp (shrincs_slh_fors_address a h.+1 i)
    [:: slh_fors_node_val pp keys a h i.*2;
        slh_fors_node_val pp keys a h i.*2.+1].
Proof. by []. Qed.

Lemma slh_fors_tag a h i : slh_hash_tag (shrincs_slh_fors_address a h i).
Proof. by []. Qed.

Section Forest.
Context (cls : tweak -> bool) (p : nat).

Fixpoint slh_fors_node_prog (keys : shrincs_slh_secret_table)
    (a : shrincs_slh_coord) (h : nat) : nat -> raw_code (bytes 16) :=
  match h with
  | 0 => fun i =>
      hcall cls (shrincs_slh_fors_address a 0 i) [:: slh_fors_secret keys a i]
  | h'.+1 => fun i =>
      l ← slh_fors_node_prog keys a h' i.*2 ;;
      r ← slh_fors_node_prog keys a h' i.*2.+1 ;;
      hcall cls (shrincs_slh_fors_address a h'.+1 i) [:: l; r]
  end.

Fixpoint slh_fors_node_trace (pp : bytes 16)
    (keys : shrincs_slh_secret_table) (a : shrincs_slh_coord) (h : nat) :
    nat -> seq tcr_call :=
  match h with
  | 0 => fun i =>
      [:: hcall_trace (shrincs_slh_fors_address a 0 i)
            [:: slh_fors_secret keys a i]]
  | h'.+1 => fun i =>
      slh_fors_node_trace pp keys a h' i.*2 ++
      slh_fors_node_trace pp keys a h' i.*2.+1 ++
      [:: hcall_trace (shrincs_slh_fors_address a h'.+1 i)
            [:: slh_fors_node_val pp keys a h' i.*2;
                slh_fors_node_val pp keys a h' i.*2.+1]]
  end.

Lemma kprog_slh_fors_node keys a h :
  forall i,
  kprog cls p (slh_fors_node_prog keys a h i)
    (fun pp => slh_fors_node_val pp keys a h i)
    (fun pp => slh_fors_node_trace pp keys a h i).
Proof.
elim: h => [|h ih] i /=.
- apply: kprog_conv (kprog_hcall cls p (shrincs_slh_fors_address a 0 i)
    [:: slh_fors_secret keys a i] (slh_fors_tag a 0 i)).
  + by move=> pp.
  + by move=> pp.
- have hb := @kprog_bind cls p _ _ _ _ _ _ _ _ (ih i.*2)
    (fun l => @kprog_bind cls p _ _ _ _ _ _ _ _ (ih i.*2.+1)
      (fun r => kprog_hcall cls p (shrincs_slh_fors_address a h.+1 i)
        [:: l; r] (slh_fors_tag a h.+1 i))).
  apply: kprog_conv hb.
  + by move=> pp.
  + by move=> pp; rewrite catA.
Qed.

(* ------------------------------------------------------------------ *)
(** ** One instance: ten trees and the compression of their roots *)

Definition slh_fors_roots_val (pp : bytes 16) keys a : seq (bytes 16) :=
  [seq slh_fors_node_val pp keys a slh_fors_height j | j <- iota 0 slh_fors_count].

Definition slh_fors_inst_prog keys a : raw_code (bytes 16) :=
  roots ← mapM (fun j => slh_fors_node_prog keys a slh_fors_height j)
    (iota 0 slh_fors_count) ;;
  hcall cls (shrincs_slh_fors_roots_address a) roots.

Definition slh_fors_roots_call pp keys a : tcr_call :=
  hcall_trace (shrincs_slh_fors_roots_address a) (slh_fors_roots_val pp keys a).

Definition slh_fors_inst_trace pp keys a : seq tcr_call :=
  flatten [seq slh_fors_node_trace pp keys a slh_fors_height j
    | j <- iota 0 slh_fors_count] ++
  [:: slh_fors_roots_call pp keys a].

Lemma kprog_slh_fors_inst keys a :
  kprog cls p (slh_fors_inst_prog keys a)
    (fun pp => shrincs_slh_sha256_hash pp (shrincs_slh_fors_roots_address a)
      (slh_fors_roots_val pp keys a))
    (fun pp => slh_fors_inst_trace pp keys a).
Proof.
rewrite /slh_fors_inst_prog.
have hm := kprog_mapM cls p
  (fun j => slh_fors_node_prog keys a slh_fors_height j)
  (fun j pp => slh_fors_node_val pp keys a slh_fors_height j)
  (fun j pp => slh_fors_node_trace pp keys a slh_fors_height j)
  (iota 0 slh_fors_count)
  (fun j => kprog_slh_fors_node keys a slh_fors_height j).
exact: (@kprog_bind cls p _ _ _
  (fun roots => hcall cls (shrincs_slh_fors_roots_address a) roots) _ _
  (fun roots pp => shrincs_slh_sha256_hash pp
    (shrincs_slh_fors_roots_address a) roots)
  (fun roots pp => [:: hcall_trace (shrincs_slh_fors_roots_address a) roots])
  hm
  (fun roots => kprog_hcall cls p (shrincs_slh_fors_roots_address a) roots
    (slh_fors_tag a 0 0))).
Qed.

(* ------------------------------------------------------------------ *)
(** ** All instances of the virtual hypertree *)

Definition slh_fors_forest_prog keys : raw_code 'unit :=
  _ ← mapM (fun n => slh_fors_inst_prog keys (slh_fors_inst n))
    (iota 0 slh_fors_instance_count) ;;
  ret tt.

Definition slh_fors_forest_trace pp keys : seq tcr_call :=
  flatten [seq slh_fors_inst_trace pp keys (slh_fors_inst n)
    | n <- iota 0 slh_fors_instance_count].

Lemma kprog_slh_fors_forest keys :
  kprog cls p (slh_fors_forest_prog keys) (fun _ => tt)
    (fun pp => slh_fors_forest_trace pp keys).
Proof.
rewrite /slh_fors_forest_prog.
have hm := kprog_mapM cls p
  (fun n => slh_fors_inst_prog keys (slh_fors_inst n))
  (fun n pp => shrincs_slh_sha256_hash pp
    (shrincs_slh_fors_roots_address (slh_fors_inst n))
    (slh_fors_roots_val pp keys (slh_fors_inst n)))
  (fun n pp => slh_fors_inst_trace pp keys (slh_fors_inst n))
  (iota 0 slh_fors_instance_count)
  (fun n => kprog_slh_fors_inst keys (slh_fors_inst n)).
have hb := @kprog_bind cls p _ _ _ (fun _ => ret tt) _ _ (fun _ _ => tt)
  (fun _ _ => [::]) hm (fun _ => kprog_ret cls p tt).
apply: kprog_conv hb.
- by [].
- by move=> pp; rewrite /slh_fors_forest_trace cats0.
Qed.

End Forest.

(* ------------------------------------------------------------------ *)
(** ** Validity *)

Section Valid.
Context (cls : tweak -> bool) (L : Locations).

Lemma slh_fors_node_prog_valid keys a h :
  forall i,
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (slh_fors_node_prog cls keys a h i).
Proof.
elim: h => [|h ih] i /=.
- exact: hcall_valid.
- eapply valid_bind; first exact: ih.
  move=> l; eapply valid_bind; first exact: ih.
  move=> r; exact: hcall_valid.
Qed.

Lemma slh_fors_inst_prog_valid keys a :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (slh_fors_inst_prog cls keys a).
Proof.
rewrite /slh_fors_inst_prog.
eapply valid_bind.
- apply: mapM_valid => j.
  exact: slh_fors_node_prog_valid.
- move=> roots; exact: hcall_valid.
Qed.

Lemma slh_fors_forest_prog_valid keys :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (slh_fors_forest_prog cls keys).
Proof.
rewrite /slh_fors_forest_prog.
eapply valid_bind.
- apply: mapM_valid => n.
  exact: slh_fors_inst_prog_valid.
- move=> _; exact: valid_ret.
Qed.

End Valid.

(* ------------------------------------------------------------------ *)
(** ** The roots class selects exactly the roots calls *)

Lemma slh_fors_node_trace_roots pp keys a h :
  forall i,
  class_calls slh_fors_roots_class (slh_fors_node_trace pp keys a h i) = [::].
Proof.
elim: h => [|h ih] i /=.
- rewrite /class_calls /=.
  have hn := slh_fors_leaf_not_roots _ (slh_fors_leaf_tweak_class a i).
  move: hn; rewrite /slh_fors_roots_class /slh_fors_tweak /=.
  by move/negbTE => ->.
- have e1 := ih i.*2.
  have e2 := ih i.*2.+1.
  rewrite /class_calls in e1 e2 |- *.
  rewrite !filter_cat e1 e2 /slh_fors_roots_class /=.
  by [].
Qed.

Lemma slh_fors_nodes_roots pp keys a H n :
  class_calls slh_fors_roots_class
    (flatten [seq slh_fors_node_trace pp keys a H j | j <- iota 0 n]) = [::].
Proof.
elim: (iota 0 n) => [|j js ih] //=.
have h1 := slh_fors_node_trace_roots pp keys a H j.
rewrite /class_calls in h1 ih |- *.
by rewrite filter_cat h1 ih.
Qed.

Lemma slh_fors_inst_trace_roots pp keys a :
  class_calls slh_fors_roots_class (slh_fors_inst_trace pp keys a) =
  [:: slh_fors_roots_call pp keys a].
Proof.
have h := slh_fors_nodes_roots pp keys a slh_fors_height slh_fors_count.
have hc : slh_fors_roots_class (slh_fors_roots_call pp keys a).1
  := slh_fors_roots_tweak_class a.
rewrite /slh_fors_inst_trace /class_calls filter_cat.
rewrite /class_calls in h.
rewrite h cat0s.
by rewrite /= hc.
Qed.

Lemma slh_fors_forest_roots pp keys (l : seq nat) :
  class_calls slh_fors_roots_class
    (flatten [seq slh_fors_inst_trace pp keys (slh_fors_inst n) | n <- l]) =
  [seq slh_fors_roots_call pp keys (slh_fors_inst n) | n <- l].
Proof.
elim: l => [|n l ih]; first by [].
cbn [map flatten].
have h1 := slh_fors_inst_trace_roots pp keys (slh_fors_inst n).
rewrite /class_calls in h1 ih |- *.
by rewrite filter_cat h1 ih.
Qed.
