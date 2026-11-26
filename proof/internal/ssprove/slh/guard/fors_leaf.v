(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.guard.fors_leaf

    The leaf filter samples the same transcript before choosing its result.
    Ignoring that result exposes identical aborts in both branches, even
    when the abstract transcript sampler is a subdistribution. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs.internal.ssprove.slh Require Import fors.leaf.
From mathcomp Require Import distr.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma fors_leaf_common_sampler (P : fors_leaf.interface) (answer : bool) :
  AdvOf (fors_leaf.G_fors_leaf P)
    (guard_calls RUN tt 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
by rewrite !bind_assoc /=.
Qed.
