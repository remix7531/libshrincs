(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.toolkit.sampler_eq

    Two stateless, import-free samplers with the same distribution are
    interchangeable at the head of a bind, whatever their code. *)

From Shrincs.internal.ssprove.lib Require Import prelude
  toolkit.relational_rules.

Import PackageNotation.
#[local] Open Scope package_scope.

Lemma Pr_code_sampler_eq {A B : choiceType} (c1 c2 : raw_code A)
    (k : A -> raw_code B) h :
  ValidCode emptym [interface] c1 ->
  ValidCode emptym [interface] c2 ->
  Pr_fst c1 = Pr_fst c2 ->
  Pr_code (x ← c1 ;; k x) h = Pr_code (x ← c2 ;; k x) h.
Proof.
move=> h1 h2 he.
by rewrite (Pr_code_fst h1) (Pr_code_fst h2) he.
Qed.

Lemma r_sampler_eq {A B : choiceType} (c1 c2 : raw_code A)
    (k1 k2 : A -> raw_code B) (pre : precond) (post : postcond B B) :
  ValidCode emptym [interface] c1 ->
  ValidCode emptym [interface] c2 ->
  Pr_fst c1 = Pr_fst c2 ->
  (forall a, ⊢ ⦃ pre ⦄ k1 a ≈ k2 a ⦃ post ⦄) ->
  ⊢ ⦃ pre ⦄ x ← c1 ;; k1 x ≈ x ← c2 ;; k2 x ⦃ post ⦄.
Proof.
move=> h1 h2 he hk.
apply: r_pr_code_rhs.
- move=> h0 hh _.
  exact: (Pr_code_sampler_eq c2 c1 k2 hh h2 h1 (esym he)).
- exact: r_scheme_bind h1 hk.
Qed.
