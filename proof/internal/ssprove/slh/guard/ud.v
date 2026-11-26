(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.guard.ud

    The hybrids of the UD ladder abort like the endpoint: SIGN and CHECK
    refuse before generation, and a second generation is refused whatever
    hybrid generated first. The batch game of a leg refuses a second
    generation, too. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common
  toolkit.denotational_rules guard.static_batch games.static_batch.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model
  bridge.table games ud.model ud.games ud.resolve ud.gen_ideal ud.final ud.pre sampling.filter.
From mathcomp.experimental_reals Require Import distr.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_ud_sign_rest slh_ud_model_sign.

Local Lemma slh_ud_sign_null s hedged q_s cm (answer : bool) :
  Pr_code (slh_ud_sign_body s hedged q_s cm ;; ret answer) empty_heap = dnull.
Proof.
rewrite /slh_ud_sign_body /getSome.
rewrite Pr_code_get get_empty_heap.
have hn : heap_init slh_state_loc = None := erefl.
rewrite hn /=.
by rewrite Pr_code_sample dlet_null_ext.
Qed.

Lemma slh_ud_sign_no_setup hedged q_s (sv : bool -> nat) V cm answer :
  AdvOf (fun b : bool => slh_ud_game hedged q_s (sv b) V)
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm 1 answer)
  = 0%R.
Proof.
apply: guard_adv_eq.
rewrite /guard_repeat.
cbn [code_link].
exact: (eq_trans
  (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
    (slh_ud_game_sign hedged q_s (sv true) V cm))
  (eq_trans (slh_ud_sign_null (sv true) hedged q_s cm answer)
    (eq_trans (esym (slh_ud_sign_null (sv false) hedged q_s cm answer))
      (esym (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
        (slh_ud_game_sign hedged q_s (sv false) V cm)))))).
Qed.

Local Opaque slh_ud_check_rest.

Local Lemma slh_ud_check_null s V candidate (answer : bool) :
  Pr_code (slh_ud_check s V candidate ;; ret answer) empty_heap = dnull.
Proof.
rewrite /slh_ud_check /getSome.
rewrite Pr_code_get get_empty_heap.
have hn : heap_init slh_state_loc = None := erefl.
rewrite hn /=.
by rewrite Pr_code_sample dlet_null_ext.
Qed.

Lemma slh_ud_check_no_setup hedged q_s (sv : bool -> nat) V
    (candidate : slh_message × slh_signature) answer :
  AdvOf (fun b : bool => slh_ud_game hedged q_s (sv b) V)
    (guard_calls (slh_CHECK, ((slh_message × slh_signature), 'bool))
      candidate 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
rewrite /guard_repeat.
cbn [code_link].
exact: (eq_trans
  (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
    (slh_ud_game_check hedged q_s (sv true) V candidate))
  (eq_trans (slh_ud_check_null (sv true) V candidate answer)
    (eq_trans (esym (slh_ud_check_null (sv false) V candidate answer))
      (esym (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
        (slh_ud_game_check hedged q_s (sv false) V candidate)))))).
Qed.

Lemma slh_ud_batch_gen_twice (s : nat) (answer : bool) :
  AdvOf (ud_G s)
    (guard_calls (batch_gen, ('unit, batch_output shrincs_thf)) tt 2 answer)
  = 0%R.
Proof. Local Opaque ud_G. exact: batch_ud_gen_twice. Qed.

Local Opaque ud_fk.

Lemma slh_p_sign_no_setup hedged q_s V cm answer :
  AdvOf (fun b : bool => slh_p_game hedged q_s b V)
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm 1 answer)
  = 0%R.
Proof.
apply: guard_adv_eq.
rewrite /guard_repeat.
cbn [code_link].
exact: (eq_trans
  (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
    (slh_p_game_sign hedged q_s true V cm))
  (eq_trans (slh_ud_sign_null ud_fpos hedged q_s cm answer)
    (esym (eq_trans
      (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
        (slh_p_game_sign hedged q_s false V cm))
      (slh_ud_sign_null ud_fpos hedged q_s cm answer))))).
Qed.

Lemma slh_p_check_no_setup hedged q_s V
    (candidate : slh_message × slh_signature) answer :
  AdvOf (fun b : bool => slh_p_game hedged q_s b V)
    (guard_calls (slh_CHECK, ((slh_message × slh_signature), 'bool))
      candidate 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
rewrite /guard_repeat.
cbn [code_link].
exact: (eq_trans
  (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
    (slh_p_game_check hedged q_s true V candidate))
  (eq_trans (slh_ud_check_null ud_fpos V candidate answer)
    (esym (eq_trans
      (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
        (slh_p_game_check hedged q_s false V candidate))
      (slh_ud_check_null ud_fpos V candidate answer))))).
Qed.

Lemma slh_ud_final_batch_gen_twice (answer : bool) :
  AdvOf ud_fG
    (guard_calls (batch_gen, ('unit, batch_output shrincs_thf)) tt 2 answer)
  = 0%R.
Proof. Local Opaque ud_fG. exact: batch_ud_gen_twice. Qed.

Local Lemma slh_filtered_check_null (K : slh_filter)
    (candidate : slh_message * slh_signature) (answer : bool) :
  Pr_code (slh_filtered_check K candidate ;; ret answer) empty_heap = dnull.
Proof.
rewrite /slh_filtered_check /getSome.
rewrite Pr_code_get get_empty_heap.
have hn : heap_init slh_state_loc = None := erefl.
rewrite hn /=.
by rewrite Pr_code_sample dlet_null_ext.
Qed.

Lemma slh_pk_sign_no_setup hedged q_s (K : bool -> slh_filter) cm answer :
  AdvOf (fun b : bool => slh_pk_game hedged q_s true (K b))
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm 1 answer)
  = 0%R.
Proof.
apply: guard_adv_eq.
rewrite /guard_repeat.
cbn [code_link].
exact: (eq_trans
  (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
    (slh_pk_game_sign hedged q_s true (K true) cm))
  (eq_trans (slh_ud_sign_null ud_fpos hedged q_s cm answer)
    (esym (eq_trans
      (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
        (slh_pk_game_sign hedged q_s true (K false) cm))
      (slh_ud_sign_null ud_fpos hedged q_s cm answer))))).
Qed.

Lemma slh_pk_check_no_setup hedged q_s (K : bool -> slh_filter)
    (candidate : slh_message × slh_signature) answer :
  AdvOf (fun b : bool => slh_pk_game hedged q_s true (K b))
    (guard_calls (slh_CHECK, ((slh_message × slh_signature), 'bool))
      candidate 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
rewrite /guard_repeat.
cbn [code_link].
exact: (eq_trans
  (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
    (slh_pk_game_check hedged q_s true (K true) candidate))
  (eq_trans (slh_filtered_check_null (K true) candidate answer)
    (esym (eq_trans
      (f_equal (fun c => Pr_code (c ;; ret answer) empty_heap)
        (slh_pk_game_check hedged q_s true (K false) candidate))
      (slh_filtered_check_null (K false) candidate answer))))).
Qed.
