(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.guard.hypertree

    The filtered stateless endpoint aborts exactly like the endpoint, for every
    filter: its GEN and SIGN are the endpoint's, and its CHECK reads the setup,
    the done flag and the log, and finalizes before it computes any verdict.
    Two filtered endpoints differ only in the terminal Boolean. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model
  bridge.table games.
From Shrincs.internal.ssprove.slh.sampling Require Import filter hop hop_resolve.
From mathcomp.experimental_reals Require Import distr.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma slh_filtered_gen_only hedged q_s (K0 K1 : slh_filter) n answer :
  Adv (slh_filtered_game hedged q_s K0) (slh_filtered_game hedged q_s K1)
    (guard_calls (slh_GEN, ('unit, slh_public_key)) tt n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
by rewrite (slh_gen_resolve hedged q_s K0 ) (slh_gen_resolve hedged q_s K1).
Qed.

Lemma slh_filtered_sign_only hedged q_s (K0 K1 : slh_filter) cm n answer :
  Adv (slh_filtered_game hedged q_s K0) (slh_filtered_game hedged q_s K1)
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
by rewrite (slh_sign_resolve hedged q_s K0) (slh_sign_resolve hedged q_s K1).
Qed.

Lemma slh_filtered_check_abort_equiv (T : choiceType) (K0 K1 : slh_filter)
    (candidate : slh_message × slh_signature) (k : raw_code T) h :
  Pr_code (bind (slh_filtered_check K0 candidate) (fun _ => k)) h =
  Pr_code (bind (slh_filtered_check K1 candidate) (fun _ => k)) h.
Proof.
rewrite /slh_filtered_check.
cbn [bind getSome].
rewrite !Pr_code_get.
case: (get_heap h slh_state_loc) => [st|] //=.
rewrite !Pr_code_get.
case: (get_heap h slh_done_loc) => //=.
Qed.

Lemma slh_filtered_check_no_key K candidate h :
  get_heap h slh_state_loc = None ->
  Pr_code (slh_filtered_check K candidate) h = Pr_code fail h.
Proof. by move=> hst; rewrite /slh_filtered_check Pr_code_get hst. Qed.

Lemma slh_filtered_check_after_check K candidate h :
  get_heap h slh_done_loc = true ->
  Pr_code (slh_filtered_check K candidate) h = Pr_code fail h.
Proof.
move=> hd.
rewrite /slh_filtered_check Pr_code_get.
case: (get_heap h slh_state_loc) => [st|] //=.
by rewrite Pr_code_get hd.
Qed.

Lemma slh_filtered_gen_advof hedged q_s (K : bool -> slh_filter) n answer :
  AdvOf (fun b : bool => slh_filtered_game hedged q_s (K b))
    (guard_calls (slh_GEN, ('unit, slh_public_key)) tt n answer) = 0%R.
Proof. exact: (slh_filtered_gen_only hedged q_s (K true) (K false) n answer). Qed.

Lemma slh_filtered_sign_advof hedged q_s (K : bool -> slh_filter) cm n answer :
  AdvOf (fun b : bool => slh_filtered_game hedged q_s (K b))
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm n answer) = 0%R.
Proof. exact: (slh_filtered_sign_only hedged q_s (K true) (K false) cm n answer). Qed.

Lemma slh_filtered_check_no_setup hedged q_s (K : bool -> slh_filter)
    (candidate : slh_message × slh_signature) answer :
  AdvOf (fun b : bool => slh_filtered_game hedged q_s (K b))
    (guard_calls (slh_CHECK, ((slh_message × slh_signature), 'bool))
      candidate 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
rewrite /guard_repeat /= !slh_check_resolve.
by rewrite /slh_filtered_check !Pr_code_get /=.
Qed.
