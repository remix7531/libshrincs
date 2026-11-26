(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.filtered_itsr

    The ITSR hop for the filtered stateless endpoint. The filtered endpoint is
    the ideal-key endpoint with the acceptance predicate of its filter, so the
    hop of [fors.cover_hop] applies to it: the success of the canonical forger
    against the filtered endpoint is the ITSR advantage of the forger composed
    with the reduction, plus its success with a forgery that is accepted and
    not covered by the digests of the signed messages. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  toolkit.relational_rules.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import params games bridge.model
  bridge.table fors.coverage fors.cover fors.cover_ideal fors.cover_hop.
From Shrincs.internal.ssprove.slh.sampling Require Import filter.

From extructures Require Import fperm.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

(** The filtered endpoint is the ideal-key endpoint with the acceptance of the
    filter: the two games have the same handlers. *)
Lemma slh_acc_filtered_perfect (K : slh_filter) hedged q_s :
  perfect slh_interface
    (slh_acc_game (slh_accept K) hedged q_s)
    (slh_filtered_game hedged q_s K).
Proof.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (fun '(h0, h1) => h0 = h1)).
- by ssprove_invariant.
simplify_eq_rel arg.
all: eapply rpost_weaken_rule; first exact: rreflexivity_rule.
all: by move=> [a s0] [b s1] [-> ->].
Qed.

Theorem slh_filtered_itsr_hop (K : slh_filter) hedged q_s LA c vc :
  Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_game hedged q_s K)%sep true =
  AdvOf (shrincs_itsr_game q_s)
    (slh_canonical_forger LA c vc ∘
      slh_itsr_reduction (slh_accept K) hedged q_s)%sep +
  Pr' (slh_canonical_forger LA c vc ∘
    slh_cover_game (slh_accept K) hedged q_s (fun a w => a && ~~ w))%sep true.
Proof.
pose A := (slh_canonical_forger LA c vc : nom_package).
have VA : ValidPackage (loc A) slh_interface A_export A by exact _.
rewrite -(@perfect_Pr slh_interface _ _ A VA
  (slh_acc_filtered_perfect K hedged q_s)).
exact: slh_itsr_hop_acc.
Qed.
