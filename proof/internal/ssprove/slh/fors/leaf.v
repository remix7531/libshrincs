(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.leaf

    The FORS leaf-consistency filter. The abstract transcript contains the
    committed leaf inputs and the selected forgery inputs after the tree and
    compression filters. Equal leaf images with
    unequal inputs give a second preimage at a committed target.

    The transcript sampler is an interface to the stateless simulator, not
    a proof that the concrete signing experiment has this distribution. The
    stateless bound does not use this filter: its leaf event is the hop of
    [fors.leaf_hop]. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From mathcomp Require Import reals distr.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Module fors_leaf.

Definition target_count (k h instances : nat) := (instances * k * 2 ^ h)%nat.
Definition target_budget (n k h : nat) := target_count k h (2 ^ n).
Definition q7 := target_budget 46 10 13.

Lemma target_count_mono k h n m :
  (n <= m)%nat -> (target_count k h n <= target_count k h m)%nat.
Proof.
move=> hnm.
apply: leq_mul; last exact: leqnn.
by apply: leq_mul; rewrite ?leqnn.
Qed.

Lemma target_count_bound n k h instances :
  (instances <= 2 ^ n)%nat ->
  (target_count k h instances <= target_budget n.+1 k h)%nat.
Proof.
move=> hi.
have hp : (2 ^ n <= 2 ^ n.+1)%nat.
{ exact: leq_pexp2l (isT : (0 < 2)%nat) (leqnSn n). }
exact: (@target_count_mono k h instances (2 ^ n.+1) (leq_trans hi hp)).
Qed.

Lemma q7_target_count_bound instances :
  (instances <= 2 ^ 45)%nat -> (target_count 10 13 instances <= q7)%nat.
Proof.
exact: (@target_count_bound 45 10 13 instances).
Qed.

Section Extraction.
Context (T : thf).

Definition target_table := chMap 'nat (th_T T × th_M T).
Definition opening : choice_type := 'nat × th_M T.

Definition image_match pp (table : target_table) (o : opening) :=
  match getm table o.1 with
  | Some (t, m) => th_eval T pp t o.2 == th_eval T pp t m
  | None => false
  end.

Definition input_match (table : target_table) (o : opening) :=
  match getm table o.1 with
  | Some (_, m) => o.2 == m
  | None => false
  end.

Definition tcr_witness pp (table : target_table) (o : opening) :=
  match getm table o.1 with
  | Some (t, m) => (o.2 != m) && (th_eval T pp t o.2 == th_eval T pp t m)
  | None => false
  end.

Fixpoint extract (table : target_table) (selected : seq opening) : option opening :=
  match selected with
  | [::] => None
  | o :: rest => if input_match table o then extract table rest else Some o
  end.

Lemma tcr_witness_match pp table o :
  tcr_witness pp table o = (image_match pp table o && ~~ input_match table o).
Proof.
rewrite /tcr_witness /image_match /input_match.
by case: (getm table o.1) => [[t m]|] //=; rewrite andbC.
Qed.

Lemma extract_none table selected :
  (extract table selected == None) = all (input_match table) selected.
Proof.
elim: selected => [|o rest ih] //=.
by case: (input_match table o) => //=.
Qed.

Lemma extract_tcr pp table selected :
  all (image_match pp table) selected ->
  ~~ all (input_match table) selected ->
  exists o, extract table selected = Some o /\ tcr_witness pp table o.
Proof.
elim: selected => [|o rest ih] //=.
move/andP=> [ho hr].
case he: (input_match table o) => /=.
- (* An equal input cannot be the new abort; continue through the signature. *)
  exact: ih hr.
- (* The first unequal input has the same committed image. *)
  move=> _; exists o; split=> //.
  by rewrite tcr_witness_match ho he.
Qed.

Lemma tcr_witness_target pp table o :
  tcr_witness pp table o ->
  exists t m, getm table o.1 = Some (t, m) /\
    o.2 != m /\ th_eval T pp t o.2 = th_eval T pp t m.
Proof.
rewrite /tcr_witness.
case he: (getm table o.1) => [[t m]|] //.
move/andP=> [hne /eqP hhash].
by exists t, m.
Qed.

End Extraction.

(** The accepted bit includes freshness, verification and preceding filters.
    The image test states the leaf invariant exposed by those filters.
    Both terminal games run exactly the same transcript sampler. *)
Record interface := {
  hash : thf;
  view : choice_type;
  transcript : dist view;
  public_seed : view -> th_PP hash;
  targets : view -> target_table hash;
  selected : view -> seq (opening hash);
  accepted : view -> bool
}.

Section Games.
Context (P : interface).

Definition before (v : view P) :=
  accepted P v && all (image_match (hash P) (public_seed P v) (targets P v))
    (selected P v).

Definition after (v : view P) :=
  before v && all (input_match (hash P) (targets P v)) (selected P v).

Definition G_fors_leaf (b : bool) : game A_export :=
  [package emptym;
    [ RUN.1 ] : { 'unit ~> 'bool } (_) {
      v ← transcript P ;;
      ret (if b then before v else after v)
    }
  ].

Definition collision (v : view P) :=
  match extract (hash P) (targets P v) (selected P v) with
  | Some o => tcr_witness (hash P) (public_seed P v) (targets P v) o
  | None => false
  end.

Lemma lost_success_tcr v : before v -> ~~ after v -> collision v.
Proof.
move=> hb.
rewrite /after hb /= => hi.
have /andP[_ himages] := hb.
have [o [he hw]] := extract_tcr (hash P) _ _ _ himages hi.
by rewrite /collision he.
Qed.

Lemma leaf_gap_bound v :
  (before v)%:R - (after v)%:R <= (collision v)%:R :> R.
Proof.
case hb: (before v).
- (* Success lost by the filter yields the extracted collision. *)
  case ha: (after v).
  + by rewrite subrr; case: (collision v).
  + have -> : collision v by apply: lost_success_tcr; rewrite ?hb ?ha.
    by rewrite subr0.
- (* The filter cannot turn an unsuccessful forgery into a success. *)
  have -> : after v = false by rewrite /after hb.
  by rewrite subrr; case: (collision v).
Qed.

End Games.
End fors_leaf.
