(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.guard.itsr

    Protocol-abort guards for [ITSR_game]. The key oracle never depends on the
    bit. The terminal check refuses a second call before it reads the log,
    and both oracles refuse every call after it, on both bits. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From mathcomp.experimental_reals Require Import distr.

Import PackageNotation itsr.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (F : khf) (E : ordType) (g : kh_K F -> kh_M F -> {fset E}) (q : nat).

Lemma itsr_query_bit_free (m : kh_M F) (n : nat) (answer : bool) :
  AdvOf (ITSR_game F E g q)
    (guard_calls (IQUERY, (kh_M F, kh_K F)) m n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma itsr_check_twice_abort (x : kh_K F × kh_M F) (answer : bool) :
  AdvOf (ITSR_game F E g q)
    (guard_calls (ICHECK, (kh_K F × kh_M F, 'bool)) x 2 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
rewrite !Pr_code_get /=.
rewrite !Pr_code_put !Pr_code_get /=.
reflexivity.
Qed.

Lemma itsr_query_after_check_abort (x : kh_K F × kh_M F) (m : kh_M F)
    (answer : bool) :
  AdvOf (ITSR_game F E g q)
    (guard_then (ICHECK, (kh_K F × kh_M F, 'bool)) x
      (IQUERY, (kh_M F, kh_K F)) m erefl answer) = 0%R.
Proof.
apply: guard_then_adv_eq.
simplify_linking.
rewrite !Pr_code_get /=.
rewrite !Pr_code_put !Pr_code_get /=.
reflexivity.
Qed.

Lemma itsr_query_done_abort (b : bool) (m : kh_M F) (h : heap) :
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve (ITSR_game F E g q b)
    (IQUERY, (kh_M F, kh_K F)) m) h = Pr_code fail h.
Proof.
move=> hdone.
simplify_linking.
by rewrite Pr_code_get hdone /=.
Qed.

Lemma itsr_query_budget_abort (b : bool) (m : kh_M F) (h : heap) :
  get_heap h itsr_done_loc = false ->
  (q <= get_heap h itsr_count_loc)%nat ->
  Pr_code (resolve (ITSR_game F E g q b)
    (IQUERY, (kh_M F, kh_K F)) m) h = Pr_code fail h.
Proof.
move=> hdone hbudget.
simplify_linking.
by rewrite Pr_code_get hdone /= Pr_code_get ltnNge hbudget /=.
Qed.

Lemma itsr_check_done_abort (b : bool) (x : kh_K F × kh_M F) (h : heap) :
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve (ITSR_game F E g q b)
    (ICHECK, (kh_K F × kh_M F, 'bool)) x) h = Pr_code fail h.
Proof.
move=> hdone.
simplify_linking.
by rewrite Pr_code_get hdone /=.
Qed.

End Guards.
