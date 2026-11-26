(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.guard.fors

    The ITSR filter samples the same transcript before choosing its result.
    Ignoring that result exposes identical aborts in both branches, even
    when the abstract transcript sampler is a subdistribution. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common
  guard.itsr.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.slh Require Import fors.itsr.
From mathcomp Require Import distr.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma fors_itsr_common_sampler (P : fors_itsr.interface) (answer : bool) :
  AdvOf (fors_itsr.G_fors_itsr P)
    (guard_calls RUN tt 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
by rewrite !bind_assoc /=.
Qed.

Lemma shrincs_itsr_check_twice_abort (q : nat)
    (x : kh_K shrincs_itsr_khf × kh_M shrincs_itsr_khf) (answer : bool) :
  AdvOf (shrincs_itsr_game q)
    (guard_calls (Shrincs.games.itsr.ICHECK,
      (kh_K shrincs_itsr_khf × kh_M shrincs_itsr_khf, 'bool)) x 2 answer) =
  0%R.
Proof.
exact: itsr_check_twice_abort.
Qed.
