(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.guard.experiment

    Abort guards cover missing setup, repeated initialization, the all-attempt
    budget and terminal finalization. CHECK has the same abort distribution in
    both worlds even for an arbitrary continuation that ignores its reply. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs.internal.ssprove.slh Require Import games.
From mathcomp.experimental_reals Require Import distr.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma slh_gen_only hedged q_s n answer :
  AdvOf (slh_ideal_eucma_game hedged q_s)
    (guard_calls (slh_GEN, ('unit, slh_public_key)) tt n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma slh_sign_only hedged q_s cm n answer :
  AdvOf (slh_ideal_eucma_game hedged q_s)
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma slh_check_no_setup hedged q_s candidate answer :
  AdvOf (slh_ideal_eucma_game hedged q_s)
    (guard_calls (slh_CHECK, ((slh_message × slh_signature), 'bool))
      candidate 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
rewrite /guard_repeat /= !slh_resolve_check.
rewrite /slh_forge_body /slh_check_body.
by rewrite !Pr_code_get /=.
Qed.

Lemma slh_check_abort_equiv (T : choiceType) b candidate (k : raw_code T) :
  bind (slh_forge_body b candidate) (fun _ => k) =
  bind (slh_check_body candidate) (fun _ => k).
Proof.
rewrite /slh_forge_body bind_assoc.
by congr (bind _ _).
Qed.

Lemma slh_sign_no_key hedged q_s cm h :
  get_heap h slh_state_loc = None ->
  Pr_code (slh_sign_body hedged q_s cm) h = Pr_code fail h.
Proof. by move=> hst; rewrite /slh_sign_body Pr_code_get hst. Qed.

Lemma slh_check_no_key b candidate h :
  get_heap h slh_state_loc = None ->
  Pr_code (slh_forge_body b candidate) h = Pr_code fail h.
Proof.
by move=> hst; rewrite /slh_forge_body /slh_check_body Pr_code_get hst
  /= Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.

Lemma slh_gen_twice h st :
  get_heap h slh_state_loc = Some st ->
  Pr_code slh_gen_body h = Pr_code fail h.
Proof. by move=> hst; rewrite /slh_gen_body Pr_code_get hst. Qed.

Lemma slh_sign_budget_abort hedged q_s cm h st :
  get_heap h slh_state_loc = Some st ->
  get_heap h slh_done_loc = false ->
  q_s <= get_heap h slh_count_loc ->
  Pr_code (slh_sign_body hedged q_s cm) h = Pr_code fail h.
Proof.
move=> hst hd hq.
by rewrite /slh_sign_body Pr_code_get hst Pr_code_get hd
  Pr_code_get ltnNge hq.
Qed.

Lemma slh_gen_after_check h :
  get_heap h slh_done_loc = true ->
  Pr_code slh_gen_body h = Pr_code fail h.
Proof.
move=> hd.
rewrite /slh_gen_body Pr_code_get.
case: (get_heap h slh_state_loc) => [st|].
- by rewrite /assertD Pr_code_sample dlet_null_ext.
- by rewrite Pr_code_get hd.
Qed.

Lemma slh_sign_after_check hedged q_s cm h :
  get_heap h slh_done_loc = true ->
  Pr_code (slh_sign_body hedged q_s cm) h = Pr_code fail h.
Proof.
move=> hd.
rewrite /slh_sign_body Pr_code_get.
case: (get_heap h slh_state_loc) => [st|] //=.
by rewrite Pr_code_get hd.
Qed.

Lemma slh_check_after_check b candidate h :
  get_heap h slh_done_loc = true ->
  Pr_code (slh_forge_body b candidate) h = Pr_code fail h.
Proof.
move=> hd.
rewrite /slh_forge_body /slh_check_body Pr_code_get.
case: (get_heap h slh_state_loc) => [st|] /=;
  last by rewrite Pr_code_sample dlet_null_ext Pr_code_fail.
by rewrite Pr_code_get hd /= Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.

Lemma slh_sign_invalid hedged q_s cm h st :
  get_heap h slh_state_loc = Some st ->
  get_heap h slh_done_loc = false ->
  get_heap h slh_count_loc < q_s ->
  ~~ slh_message_valid cm ->
  Pr_code (slh_sign_body hedged q_s cm) h =
  Pr_code (ret None)
    (set_heap (set_heap h slh_count_loc (get_heap h slh_count_loc).+1)
      slh_log_loc (cm :: get_heap h slh_log_loc)).
Proof.
move=> hst hd hq hm.
by rewrite /slh_sign_body Pr_code_get hst Pr_code_get hd Pr_code_get hq
  Pr_code_put Pr_code_get get_set_heap_neq // Pr_code_put (negbTE hm).
Qed.
