(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.guard.static_batch

    The static batch experiments reject a pin in their target class and
    a second generation attempt in either branch. PRE checking also
    refuses an uninitialized batch. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common
  toolkit.denotational_rules games.static_batch games.static_pre_batch.
From mathcomp.experimental_reals Require Import distr.
From Shrincs Require Import games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (target_class : th_T T -> bool) (p : nat)
  (pin : th_T T × th_M T) (ts : seq (option (th_T T))).

Lemma batch_ud_gen_invalid_pin (answer : bool) :
  target_class pin.1 ->
  AdvOf (G_batch_ud T target_class p pin ts)
    (guard_calls (batch_gen, ('unit, batch_output T)) tt 1 answer) = 0%R.
Proof.
move=> hclass.
apply: guard_adv_eq.
simplify_linking.
by rewrite !Pr_code_get /= hclass /=.
Qed.

Lemma batch_ud_gen_phase_abort (b : bool) (h : heap) :
  get_heap h batch_done_loc = true ->
  Pr_code (resolve (G_batch_ud T target_class p pin ts b)
    (batch_gen, ('unit, batch_output T)) tt) h = Pr_code fail h.
Proof.
move=> hdone.
simplify_linking.
by rewrite Pr_code_get hdone /=.
Qed.

Lemma batch_pre_gen_invalid_pin (answer : bool) :
  target_class pin.1 ->
  AdvOf (G_batch_pre T target_class p pin ts)
    (guard_calls (batch_gen, ('unit, batch_output T)) tt 1 answer) = 0%R.
Proof.
move=> hclass.
apply: guard_adv_eq.
simplify_linking.
by rewrite !Pr_code_get /= hclass /=.
Qed.

Lemma batch_pre_gen_phase_abort (b : bool) (h : heap) :
  get_heap h batch_done_loc = true ->
  Pr_code (resolve (G_batch_pre T target_class p pin ts b)
    (batch_gen, ('unit, batch_output T)) tt) h = Pr_code fail h.
Proof.
move=> hdone.
simplify_linking.
by rewrite Pr_code_get hdone /=.
Qed.

Lemma batch_pre_check_no_setup (x : 'nat × th_M T) (answer : bool) :
  AdvOf (G_batch_pre T target_class p pin ts)
    (guard_calls (batch_check, ('nat × th_M T, 'bool)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
case: x => [j m].
by rewrite /batch_pre_check !Pr_code_get /=.
Qed.

End Guards.

Section GuardsTwice.
Context (T : thf) (target_class : th_T T -> bool) (p : nat)
  (pin : th_T T × th_M T) (ts : seq (option (th_T T))).

Local Lemma batch_ud_gen_twice_null (b answer : bool) :
  Pr_code (code_link (guard_repeat (batch_gen, ('unit, batch_output T)) tt 2 answer)
    (G_batch_ud T target_class p pin ts b)) empty_heap = distr.dnull.
Proof.
simplify_linking.
repeat setoid_rewrite bind_assoc.
rewrite !Pr_code_get /=.
case hc: (target_class pin.1).
- by rewrite /assertD /= Pr_code_sample dlet_null_ext.
- rewrite /assertD /=.
  rewrite Pr_code_get get_empty_heap /=.
  repeat setoid_rewrite bind_assoc.
  rewrite /th_dPP.
  apply: Pr_code_bind_null => y h'.
  rewrite /=.
  rewrite Pr_code_put.
  apply: Pr_code_bind_null => z h''.
  rewrite /=.
  rewrite !Pr_code_put Pr_code_get get_set_heap_eq /=.
  by rewrite Pr_code_sample dlet_null_ext.
Qed.

Lemma batch_ud_gen_twice (answer : bool) :
  AdvOf (G_batch_ud T target_class p pin ts)
    (guard_calls (batch_gen, ('unit, batch_output T)) tt 2 answer) = 0%R.
Proof.
apply: guard_adv_eq.
by rewrite !batch_ud_gen_twice_null.
Qed.

End GuardsTwice.
