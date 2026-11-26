(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.nominal_bridge

    Alpha-equivalence of the DSPR measure and the plain-link run form of
    separated reductions. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_terminal.
From Shrincs Require Import games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Lemma measure_alpha (T : thf)
    (B B' : package (dspr.I_DSPR_prefix T) dspr.candidate_export) :
  alpha (B : nom_package) (B' : nom_package) ->
  alpha (dspr.measure T B : nom_package) (dspr.measure T B' : nom_package).
Proof.
move=> [pi hpi].
exists pi.
apply: eq_nom_package.
- have hl := congr1 loc hpi.
  rewrite /= in hl.
  by rewrite /= -hl.
- have hv := congr1 val hpi.
  rewrite /= in hv.
  rewrite /dspr.measure /= -hv /rename /=.
  apply/eq_fmap => k.
  rewrite mapmE !setmE.
  case: (k == 0%nat) => //=.
  rewrite /rename /=.
  congr (Some _).
  congr (mkdef _ _ _).
  apply: functional_extensionality => u.
  rewrite mcode_bind.
  congr (bind _ _).
  exact: rename_resolve.
Qed.

Lemma measure_probability_disj (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat)
    (B : package (dspr.I_DSPR_prefix T) dspr.candidate_export) b :
  disj (dspr.measure T B : nom_package)
    (dspr.DSPR_game T encode target_class p b : nom_package) ->
  Pr' (dspr.measure T B ∘ dspr.DSPR_game T encode target_class p b)%sep true =
  dfst (Pr_code (candidate ← code_link
      (resolve B (mkopsig dspr.DRUN 'unit ('nat × 'bool)) tt)
      (dspr.DSPR_game T encode target_class p b) ;;
    dspr.check_body T encode b candidate) empty_heap) true.
Proof.
move=> hd.
rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link
  /dspr.measure /resolve /= coerce_kleisliE code_link_bind.
congr (dfst (Pr_code _ empty_heap) true).
apply: bind_cong; first reflexivity.
apply: functional_extensionality => candidate.
cbn [rename rename_code_def code_link].
simplify_linking.
change (bind (dspr.check_body T encode b candidate) (fun x => ret x) =
  dspr.check_body T encode b candidate).
exact: bind_ret.
Qed.
