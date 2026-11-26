(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.guard.fors_dspr

    Protocol-abort guards for the public FORS leaf DSPR game of schemes.v.
    They instantiate the generic DSPR guards at the concrete hash. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common
  guard.dspr games.dspr.
From Shrincs Require Import games schemes.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (p : nat).

Lemma fors_dspr_query_common (x : th_T shrincs_thf × dspr.node) (n : nat)
  (answer : bool) :
  AdvOf (shrincs_fors_dspr_game p)
    (guard_calls (dspr.DQUERY, (th_T shrincs_thf × dspr.node,
      th_N shrincs_thf)) x n answer) = 0%R.
Proof. exact: dspr_query_common. Qed.

Lemma fors_dspr_reveal_common (n : nat) (answer : bool) :
  AdvOf (shrincs_fors_dspr_game p)
    (guard_calls (dspr.DGETPP, ('unit, th_PP shrincs_thf)) tt n answer) = 0%R.
Proof. exact: dspr_reveal_common. Qed.

Lemma fors_dspr_eval_common (x : th_T shrincs_thf × th_M shrincs_thf) (n : nat)
  (answer : bool) :
  AdvOf (shrincs_fors_dspr_game p)
    (guard_calls (EVAL, (th_T shrincs_thf × th_M shrincs_thf,
      th_N shrincs_thf)) x n answer) = 0%R.
Proof. exact: dspr_eval_common. Qed.

Lemma fors_dspr_check_no_setup (x : 'nat × 'bool) (answer : bool) :
  AdvOf (shrincs_fors_dspr_game p)
    (guard_calls (dspr.DCHECK, ('nat × 'bool, 'bool)) x 1 answer) = 0%R.
Proof. exact: dspr_check_no_setup. Qed.

End Guards.
