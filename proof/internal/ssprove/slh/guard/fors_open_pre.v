(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.guard.fors_open_pre

    Protocol-abort guards for the OpenPRE game of the FORS leaf secrets that
    the simulation runs on. They instantiate the generic OpenPRE guards at
    the concrete hash and the leaf class. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common
  guard.open_pre games.open_pre.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.slh Require Import fors.sim.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma fors_open_pre_query_common (n : nat) (answer : bool) :
  AdvOf fors_open_pre
    (guard_calls (open_pre.OQUERY, ('unit, 'list (th_N sim_T))) tt n answer)
  = 0%R.
Proof. exact: open_pre_query_common. Qed.

Lemma fors_open_pre_reveal_common (n : nat) (answer : bool) :
  AdvOf fors_open_pre
    (guard_calls (open_pre.OREVEAL, ('unit, th_PP sim_T)) tt n answer) = 0%R.
Proof. exact: open_pre_reveal_common. Qed.

Lemma fors_open_pre_open_common (j n : nat) (answer : bool) :
  AdvOf fors_open_pre
    (guard_calls (open_pre.OOPEN, ('nat, dspr.node)) j n answer) = 0%R.
Proof. exact: open_pre_open_common. Qed.

Lemma fors_open_pre_eval_common (x : th_T sim_T × th_M sim_T) (n : nat)
  (answer : bool) :
  AdvOf fors_open_pre
    (guard_calls (EVAL, (th_T sim_T × th_M sim_T, th_N sim_T)) x n answer)
  = 0%R.
Proof. exact: open_pre_eval_common. Qed.

Lemma fors_open_pre_check_no_setup (x : 'nat × dspr.node) (answer : bool) :
  AdvOf fors_open_pre
    (guard_calls (open_pre.OCHECK, ('nat × dspr.node, 'bool)) x 1 answer)
  = 0%R.
Proof. exact: open_pre_check_no_setup. Qed.
