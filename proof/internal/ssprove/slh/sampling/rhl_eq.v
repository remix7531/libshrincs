(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.sampling.rhl_eq

    Replacing a side of a relational judgement by an equal code. Using these
    lemmas instead of rewriting keeps the unifier from unfolding packages. *)

From Shrincs.internal.ssprove.lib Require Import prelude.

Import PackageNotation.
#[local] Open Scope package_scope.

Lemma rhl_eq_l {A B : choiceType} (P : precond) (Q : postcond A B)
    (c c2 : raw_code A) (d : raw_code B) :
  c = c2 -> ⊢ ⦃ P ⦄ c2 ≈ d ⦃ Q ⦄ -> ⊢ ⦃ P ⦄ c ≈ d ⦃ Q ⦄.
Proof. by move=> ->. Qed.

Lemma rhl_eq_r {A B : choiceType} (P : precond) (Q : postcond A B)
    (c : raw_code A) (d d2 : raw_code B) :
  d = d2 -> ⊢ ⦃ P ⦄ c ≈ d2 ⦃ Q ⦄ -> ⊢ ⦃ P ⦄ c ≈ d ⦃ Q ⦄.
Proof. by move=> ->. Qed.
