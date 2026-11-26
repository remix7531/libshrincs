(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.guard.cover

    Protocol-abort guards for the cover game. Its terminal bit is applied
    after every aborting read, so the bit never changes an abort: without
    a key every request aborts on both bits, and a finished endpoint refuses
    the terminal check. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common
  toolkit.probability.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.slh Require Import games fors.cover fors.cover_ideal.
From mathcomp.experimental_reals Require Import distr.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma slh_cover_sign_no_key acc hedged q_s (cm : slh_message) (answer : bool) :
  AdvOf (fun b => slh_cover_game acc hedged q_s (fun a w => a && (b && w)))
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm 1
      answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
rewrite !Pr_code_get /=.
reflexivity.
Qed.

Lemma slh_cover_check_no_key acc hedged q_s (x : slh_message × slh_signature)
    (answer : bool) :
  AdvOf (fun b => slh_cover_game acc hedged q_s (fun a w => a && (b && w)))
    (guard_calls (slh_CHECK, (slh_message × slh_signature, 'bool)) x 1
      answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
rewrite !Pr_code_get /=.
reflexivity.
Qed.

Lemma slh_cover_check_done_abort acc hedged q_s (b : bool)
    (x : slh_message × slh_signature) (h : heap) :
  get_heap h slh_state_loc <> None ->
  get_heap h slh_done_loc = true ->
  Pr_code (resolve
    (slh_cover_game acc hedged q_s (fun a w => a && (b && w)))
    (slh_CHECK, (slh_message × slh_signature, 'bool)) x) h =
  Pr_code fail h.
Proof.
move=> hs hd.
simplify_linking.
rewrite Pr_code_get.
case: (get_heap h slh_state_loc) hs => [st|] // _.
rewrite assertD_true /= Pr_code_get hd /=.
reflexivity.
Qed.

(** The ideal-key endpoint with an acceptance predicate: the predicate is
    applied after every aborting read, so it never changes an abort. *)
Lemma slh_acc_sign_no_key (acc : bool -> slh_acc_fn) hedged q_s
    (cm : slh_message) (answer : bool) :
  AdvOf (fun b => slh_acc_game (acc b) hedged q_s)
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm 1
      answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
rewrite !Pr_code_get /=.
reflexivity.
Qed.

Lemma slh_acc_check_no_key (acc : bool -> slh_acc_fn) hedged q_s
    (x : slh_message × slh_signature) (answer : bool) :
  AdvOf (fun b => slh_acc_game (acc b) hedged q_s)
    (guard_calls (slh_CHECK, (slh_message × slh_signature, 'bool)) x 1
      answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
rewrite !Pr_code_get /=.
reflexivity.
Qed.

Lemma slh_acc_check_done_abort (acc : slh_acc_fn) hedged q_s
    (x : slh_message × slh_signature) (h : heap) :
  get_heap h slh_state_loc <> None ->
  get_heap h slh_done_loc = true ->
  Pr_code (resolve (slh_acc_game acc hedged q_s)
    (slh_CHECK, (slh_message × slh_signature, 'bool)) x) h =
  Pr_code fail h.
Proof.
move=> hs hd.
simplify_linking.
rewrite Pr_code_get.
case: (get_heap h slh_state_loc) hs => [st|] // _.
rewrite assertD_true /= Pr_code_get hd /=.
reflexivity.
Qed.
