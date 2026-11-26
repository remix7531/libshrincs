(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_probability

    Complete-run observations of the adaptive OpenPRE simulation. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_simulation games.open_pre_terminal.
From Shrincs Require Import games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma r_open_pre_dspr_run (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T))
    (ts_nonempty : ts != [::]) b LA (c : raw_code ('nat × dspr.node))
    (vc : ValidCode LA (open_pre.I_prefix T) c) :
  fseparate LA (open_pre.locations T) ->
  fseparate LA (dspr.locations T) ->
  ⊢ ⦃ fun '(h0, h1) => open_pre_dspr_inv T ts (h0, h1) ⦄
    (candidate ← code_link c
       (open_pre.G_open_pre T encode target_class p ts b) ;;
     open_pre_dspr_check_body T encode ts b candidate)
  ≈ (candidate ← code_link
       (code_link c (open_pre_dspr.R_capture T target_class p ts))
       (dspr.DSPR_game T encode target_class p b) ;;
     out ← code_link
       (resolve (open_pre_dspr.R_capture T target_class p ts)
         (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool))
         candidate)
       (dspr.DSPR_game T encode target_class p b) ;;
     dspr.check_body T encode b out)
  ⦃ fun '(x, _) '(y, _) => x = y ⦄.
Proof.
move=> hopen hdspr.
eapply r_bind.
- exact: r_open_pre_dspr_prefix T encode target_class p ts ts_nonempty b
    LA ('nat × dspr.node) c vc hopen hdspr.
- move=> x y.
  apply rpre_hypothesis_rule => h0 h1 [he hpre].
  subst y.
  eapply rpre_weaken_rule; first exact: r_open_pre_dspr_check.
  by move=> s0 s1 /= [-> ->].
Qed.

Local Lemma open_pre_pr_eq (pre : precond) (c0 c1 : raw_code 'bool)
    h0 h1 z :
  ⊢ ⦃ pre ⦄ c0 ≈ c1 ⦃ fun '(x, _) '(y, _) => x = y ⦄ ->
  pre (h0, h1) ->
  dfst (Pr_code c0 h0) z = dfst (Pr_code c1 h1) z.
Proof.
move=> h hp.
have hsem := to_sem_jdg _ _ _ _ h.
have hpost (x y : bool * heap) :
    (fun '(a, _) '(b, _) => a = b) x y ->
    (x.1 == z) <-> (y.1 == z).
{ case: x => a s0; case: y => b s1 /= => ->.
  reflexivity. }
have he := RulesStateProb.Pr_eq
  (A := fun x : bool * heap => x.1 == z)
  (B := fun x : bool * heap => x.1 == z)
  pre (fun '(x, _) '(y, _) => x = y)
  (repr c0) (repr c1) hsem hp hpost.
cbn in he.
rewrite /Pr_code /StateTransfThetaDens.thetaFstd
  /SubDistr.SDistr_obligation_2 /=.
rewrite !dmarginE !dletE.
rewrite /pr in he.
rewrite /TransformingLaxMorph.rlmm_from_lmla_obligation_1
  /SubDistr.SDistr_obligation_2
  /OrderEnrichedRelativeAdjunctionsExamples.ToTheS_obligation_1
  /= ?SDistr_rightneutral.
under eq_psum do rewrite dunit1E GRing.mulrC.
under [in RHS]eq_psum do rewrite dunit1E GRing.mulrC.
rewrite /OrderEnrichedRelativeAdjunctionsExamples.ToTheS_obligation_1
  /SubDistr.SDistr_obligation_2 /= ?SDistr_rightneutral.
exact: he.
Qed.

Lemma open_pre_dspr_run_probability (T : thf)
    (encode : dspr.node -> th_M T) (target_class : th_T T -> bool)
    (p : nat) (ts : seq (th_T T)) (ts_nonempty : ts != [::]) b LA
    (c : raw_code ('nat × dspr.node))
    (vc : ValidCode LA (open_pre.I_prefix T) c) z :
  fseparate LA (open_pre.locations T) ->
  fseparate LA (dspr.locations T) ->
  dfst (Pr_code
    (candidate ← code_link c
       (open_pre.G_open_pre T encode target_class p ts b) ;;
     open_pre_dspr_check_body T encode ts b candidate) empty_heap) z =
  dfst (Pr_code
    (candidate ← code_link
       (code_link c (open_pre_dspr.R_capture T target_class p ts))
       (dspr.DSPR_game T encode target_class p b) ;;
     out ← code_link
       (resolve (open_pre_dspr.R_capture T target_class p ts)
         (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool))
         candidate)
       (dspr.DSPR_game T encode target_class p b) ;;
     dspr.check_body T encode b out) empty_heap) z.
Proof.
move=> hopen hdspr.
apply: (open_pre_pr_eq _ _ _ _ _ _
  (r_open_pre_dspr_run T encode target_class p ts ts_nonempty b LA c vc
    hopen hdspr)).
exact: (inv_empty (Invariant := open_pre_dspr_invariant T ts)).
Qed.
