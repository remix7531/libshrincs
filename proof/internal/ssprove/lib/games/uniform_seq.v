(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.uniform_seq

    The law of a sequence of independent uniform nodes is invariant under
    applying a bijection to one coordinate. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.defer toolkit.sample_seq.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Lemma dmargin_uniform_inj (X : finType) (s : X -> X) :
  injective s ->
  dmargin s (drat (enum X) : {distr X / R}) = drat (enum X).
Proof.
move=> hs.
have hb := injF_bij hs; case: hb => g gK sK.
apply: distr_ext => y.
rewrite -(sK y) (byte_sampling.dmargin_inj_at _ _ s hs).
by rewrite !uniform_finite_point.
Qed.

Lemma Pr_fst_bind (A B : choiceType) (c : raw_code A) (f : A -> raw_code B) :
  ValidCode emptym [interface] c ->
  Pr_fst (x ← c ;; f x) = \dlet_(x <- Pr_fst c) Pr_fst (f x).
Proof.
move=> vc.
rewrite /Pr_fst Pr_code_fst // dfst_dlet_commut.
reflexivity.
Qed.

Definition useq (n : nat) : {distr (seq dspr.node) / R} :=
  Pr_fst (sample_seq open_pre.node_sampler n).

Lemma Pr_fst_node_sampler :
  Pr_fst open_pre.node_sampler =
    (drat (enum dspr.finite_node) : {distr dspr.node / R}).
Proof.
rewrite /Pr_fst /open_pre.node_sampler /= Pr_code_sample.
rewrite dfst_dlet_commut.
transitivity (\dlet_(x <- (drat (enum dspr.finite_node) : {distr dspr.node / R}))
  dunit x).
- apply: eq_dlet => x.
  apply: distr_ext => z'.
  rewrite Pr_code_ret.
  exact: dmargin_dunit.
- apply: distr_ext => z.
  exact: dlet_dunit_id.
Qed.

Lemma useq_S n :
  useq n.+1 = \dlet_(x <- (drat (enum dspr.finite_node) : {distr dspr.node / R}))
    \dlet_(xs <- useq n) dunit (x :: xs).
Proof.
rewrite /useq /= /Pr_fst Pr_code_sample dfst_dlet_commut.
apply: eq_dlet => x.
change (Pr_fst (xs ← sample_seq open_pre.node_sampler n ;; ret (x :: xs)) =
  \dlet_(xs <- Pr_fst (sample_seq open_pre.node_sampler n)) dunit (x :: xs)).
rewrite Pr_fst_bind.
apply: eq_dlet => xs.
by rewrite Pr_fst_ret.
Qed.

Fixpoint rotseq {A : Type} (s : A -> A) (j : nat) (xs : seq A) : seq A :=
  match xs, j with
  | x :: xs', 0%nat => s x :: xs'
  | x :: xs', j'.+1 => x :: rotseq s j' xs'
  | [::], _ => [::]
  end.

Lemma useq_0 : useq 0 = dunit [::].
Proof. by rewrite /useq /= Pr_fst_ret. Qed.

Lemma dmargin_useq_S (f : seq dspr.node -> seq dspr.node) n :
  dmargin f (useq n.+1) =
  \dlet_(x <- (drat (enum dspr.finite_node) : {distr dspr.node / R}))
    \dlet_(xs <- useq n) dunit (f (x :: xs)).
Proof.
rewrite useq_S dmarginE dlet_dlet_ext.
apply: eq_dlet => x.
by rewrite dlet_dlet_ext; apply: eq_dlet => xs; rewrite dlet_unit_ext.
Qed.

Lemma useq_rot (s : dspr.finite_node -> dspr.finite_node) j n :
  injective s ->
  dmargin (rotseq s j) (useq n) = useq n.
Proof.
move=> hs.
elim: n j => [|n ih] j.
- by rewrite useq_0 dmarginE dlet_unit_ext /=; case: j.
- rewrite dmargin_useq_S useq_S.
  case: j => [|j] /=.
  + have e := dlet_dmargin_ext s
      (drat (enum dspr.finite_node) : {distr dspr.finite_node / R})
      (fun y : dspr.finite_node => \dlet_(xs <- useq n) dunit (y :: xs)).
    rewrite (dmargin_uniform_inj _ s hs) in e.
    exact: esym e.
  + apply: eq_dlet => x.
    rewrite -{2}(ih j).
    exact: esym (dlet_dmargin_ext (rotseq s j) (useq n)
      (fun xs' => dunit (x :: xs'))).
Qed.
