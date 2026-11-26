(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.guard.dspr

    Prefix operations are independent of the decision bit. A terminal
    check before revelation aborts identically in both branches. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common games.dspr.
From Shrincs Require Import games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat).

Lemma dspr_query_common (x : th_T T × dspr.node) (n : nat) (answer : bool) :
  AdvOf (dspr.DSPR_game T encode target_class p)
    (guard_calls (dspr.DQUERY, (th_T T × dspr.node, th_N T)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma dspr_reveal_common (n : nat) (answer : bool) :
  AdvOf (dspr.DSPR_game T encode target_class p)
    (guard_calls (dspr.DGETPP, ('unit, th_PP T)) tt n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma dspr_eval_common (x : th_T T × th_M T) (n : nat) (answer : bool) :
  AdvOf (dspr.DSPR_game T encode target_class p)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma dspr_check_no_setup (x : 'nat × 'bool) (answer : bool) :
  AdvOf (dspr.DSPR_game T encode target_class p)
    (guard_calls (dspr.DCHECK, ('nat × 'bool, 'bool)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
by rewrite /dspr.check_body !Pr_code_get /=.
Qed.

End Guards.
