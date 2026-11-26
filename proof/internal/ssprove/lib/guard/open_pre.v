(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.guard.open_pre

    Static OpenPRE prefix oracles are identical on both bits. The terminal
    protocol rejects invalid setup before inspecting the decision bit. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common games.open_pre.
From Shrincs Require Import games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)).

Lemma open_pre_query_common (n : nat) (answer : bool) :
  AdvOf (open_pre.G_open_pre T encode target_class p ts)
    (guard_calls (open_pre.OQUERY, ('unit, 'list (th_N T))) tt n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma open_pre_reveal_common (n : nat) (answer : bool) :
  AdvOf (open_pre.G_open_pre T encode target_class p ts)
    (guard_calls (open_pre.OREVEAL, ('unit, th_PP T)) tt n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma open_pre_open_common (j n : nat) (answer : bool) :
  AdvOf (open_pre.G_open_pre T encode target_class p ts)
    (guard_calls (open_pre.OOPEN, ('nat, dspr.node)) j n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma open_pre_eval_common (x : th_T T × th_M T) (n : nat) (answer : bool) :
  AdvOf (open_pre.G_open_pre T encode target_class p ts)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma open_pre_check_no_setup (x : 'nat × dspr.node) (answer : bool) :
  AdvOf (open_pre.G_open_pre T encode target_class p ts)
    (guard_calls (open_pre.OCHECK, ('nat × dspr.node, 'bool)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
by rewrite /open_pre.check_body !Pr_code_get /=.
Qed.

End Guards.

Section TerminalGuards.
Context (T : thf) (encode : dspr.node -> th_M T) (ts : seq (th_T T)).

Lemma open_pre_check_opened b candidate h :
  candidate.1 \in get_heap h open_pre.opened_loc ->
  Pr_code (open_pre.check_body T encode ts b candidate) h = Pr_code fail h.
Proof.
move=> ho.
rewrite /open_pre.check_body Pr_code_fail Pr_code_get.
case: (get_heap h open_pre.done_loc).
- by rewrite /= Pr_code_sample dlet_null_ext.
- rewrite /= Pr_code_get.
  case: (get_heap h open_pre.initialized_loc).
  2: by rewrite /= Pr_code_sample dlet_null_ext.
  rewrite /= Pr_code_get.
  case: (get_heap h open_pre.revealed_loc).
  2: by rewrite /= Pr_code_sample dlet_null_ext.
  rewrite /= Pr_code_get.
  case: (get_heap h (open_pre.pp_loc T)) => [pp|].
  2: by rewrite /= Pr_code_sample dlet_null_ext.
  by rewrite /= !Pr_code_get ho /= Pr_code_sample dlet_null_ext.
Qed.

Lemma open_pre_check_done b candidate h :
  get_heap h open_pre.done_loc = true ->
  Pr_code (open_pre.check_body T encode ts b candidate) h = Pr_code fail h.
Proof.
move=> hd.
by rewrite /open_pre.check_body Pr_code_get hd /=
  Pr_code_sample dlet_null_ext.
Qed.

End TerminalGuards.
