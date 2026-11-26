(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_bound

    The generic OpenPRE bound. The canonical forger's success against the
    OpenPRE game is at most the one-sided DSPR gap of its capture reduction
    plus three times the SM-TCR advantage of its collision reduction. The
    statement carries no separation hypotheses: the reductions are separated
    nominal links and the adversary is renamed apart inside the proof. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_terminal games.open_pre_simulation
  games.open_pre_probability games.defer games.open_pre_defer
  games.open_pre_average games.open_pre_events games.tcr_prefix
  games.tcr_run games.nominal_bridge games.open_pre_run
  games.open_pre_bridge toolkit.relational_rules.
From Shrincs Require Import games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Bound.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)).

(** The hidden preimage of the committed slot is the one the view evaluates. *)
Lemma exo_view q s x :
  exo T encode ts q = Some (s, x) ->
  s.2 = th_eval T s.1.1.1 s.1.1.2 (encode x).
Proof.
rewrite /exo.
case: (get_heap q.2 (open_pre.pp_loc T)) => [pp|] //.
case: (open_pre.target_at T ts _ _) => [[t y]|] //.
case: ifP => // _ [<- <-] /=.
reflexivity.
Qed.

Lemma exo_event_congr (Psi1 Psi2 : view T -> dspr.node -> bool) :
  (forall s x, s.2 = th_eval T s.1.1.1 s.1.1.2 (encode x) ->
    Psi1 s x = Psi2 s x) ->
  exo_event T encode ts Psi1 = exo_event T encode ts Psi2.
Proof.
move=> h.
apply: functional_extensionality => q.
rewrite /exo_event.
case hq: (exo T encode ts q) => [[s x]|] //.
apply: h.
exact: exo_view hq.
Qed.

(** The success event of the canonical check, as an event of the run. *)
Lemma open_pre_success_event (c : raw_code ('nat × dspr.node)) :
  dfst (Pr_code (candidate ← code_link c
      (open_pre.G_open_pre T encode target_class p ts true) ;;
    open_pre.check_body T encode ts true candidate) empty_heap) true =
  \P_[runmu T encode target_class p ts true c]
    (exo_event T encode ts (fun s _ => psi_succ T encode s)).
Proof.
pose rf := fun (pp : th_PP T) (t : th_T T) (x m : dspr.node) =>
  th_eval T pp t (encode m) == th_eval T pp t (encode x).
have hc : (fun candidate => open_pre.check_body T encode ts true candidate) =
    (fun candidate => chk_code T ts rf candidate) by [].
rewrite (_ : (candidate ← _ ;; open_pre.check_body T encode ts true candidate) =
  (candidate ← code_link c
    (open_pre.G_open_pre T encode target_class p ts true) ;;
   chk_code T ts rf candidate)) //.
rewrite (chk_run T encode target_class p ts rf true c).
congr (\P_[_] _).
apply: exo_event_congr => s x hs.
rewrite /psi_succ /vfun /slot_fun /rf /= hs.
by [].
Qed.

(** The DSPR experiment on the capture simulation is the decision event of
    the OpenPRE run. *)
Lemma dspr_run_event (ts_nonempty : ts != [::]) b LA
    (c : raw_code ('nat × dspr.node))
    (vc : ValidCode LA (open_pre.I_prefix T) c) :
  fseparate LA (open_pre.locations T) ->
  fseparate LA (dspr.locations T) ->
  dfst (Pr_code
    (candidate ← code_link
       (code_link c (open_pre_dspr.R_capture T target_class p ts))
       (dspr.DSPR_game T encode target_class p b) ;;
     out ← code_link
       (resolve (open_pre_dspr.R_capture T target_class p ts)
         (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool))
         candidate)
       (dspr.DSPR_game T encode target_class p b) ;;
     dspr.check_body T encode b out) empty_heap) true =
  \P_[runmu T encode target_class p ts true c]
    (exo_event T encode ts (psi_dec T encode b)).
Proof.
move=> hopen hdspr.
rewrite -(open_pre_dspr_run_probability T encode target_class p ts ts_nonempty
  b LA c vc true hopen hdspr).
pose rf := fun (pp : th_PP T) (t : th_T T) (x m : dspr.node) =>
  let sp := dspr.has_second_preimage T encode pp t x in
  if b then sp == (x != m) else sp.
rewrite (_ : (candidate ← _ ;; open_pre_dspr_check_body T encode ts b candidate) =
  (candidate ← code_link c
    (open_pre.G_open_pre T encode target_class p ts b) ;;
   chk_code T ts rf candidate)) //.
rewrite (chk_run T encode target_class p ts rf b c).
have hb : runmu T encode target_class p ts b c =
    runmu T encode target_class p ts true c.
{ rewrite /runmu.
  clear rf.
  case: b => //.
  by rewrite (open_pre_prefix_link T encode target_class p ts _ _ c vc). }
rewrite hb.
congr (\P_[_] _).
apply: exo_event_congr => s x hs.
rewrite /psi_dec /rf /vfun /slot_fun /dspr.has_second_preimage /fiber_guess /=.
clear rf hb.
case: b => //=.
by rewrite orbF.
Qed.

End Bound.

Theorem open_pre_bound (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T))
    (hinj : forall x y : dspr.node, encode x = encode y -> x = y)
    (LA : Locations) (c : raw_code ('nat × dspr.node))
    (vc : ValidCode LA (open_pre.I_prefix T) c) :
  AdvOf (open_pre.G_open_pre T encode target_class p ts)
    (open_pre.canonical_forger T LA c vc) <=
  dspr.AdvOf (fun b => dspr.DSPR_game T encode target_class p b)
    (open_pre_dspr.reduction T target_class p ts LA c vc) +
  3 * AdvOf (smtcr.SMTCR_game T target_class p)
    (open_pre_tcr.reduction T encode target_class p ts LA c vc).
Proof.
case: (altP (ts =P [::])) => [hts|hts].
- (* no targets: the canonical forger never wins *)
  subst ts.
  have h0 := open_pre_empty_advantage T encode target_class p LA c vc.
  rewrite h0.
  apply: addr_ge0.
  + rewrite /dspr.AdvOf /dspr.success_gap.
    by rewrite Order.TotalTheory.le_max lexx.
  + apply: mulr_ge0; first by [].
    by rewrite AdvE; exact: normr_ge0.
- (* rename the adversary apart from every game and reduction *)
  set pi := fresh (((open_pre.locations T : Locations),
    (dspr.locations T : Locations)), (smtcr_locs T : Locations)) LA.
  have hdis : disj (((open_pre.locations T : Locations),
      (dspr.locations T : Locations)), (smtcr_locs T : Locations)) (pi ∙ LA)
    := fresh_disjoint.
  rewrite /disj supp_prod supp_prod !fdisjointUl in hdis.
  case/andP: hdis => /andP [hd1 hd2] hd3.
  have hopen : fseparate (pi ∙ LA : Locations) (open_pre.locations T).
  { rewrite fseparate_disj /disj fdisjoint_sym.
    exact: hd1. }
  have hdspr : fseparate (pi ∙ LA : Locations) (dspr.locations T).
  { rewrite fseparate_disj /disj fdisjoint_sym.
    exact: hd2. }
  have hsm : fseparate (pi ∙ LA : Locations) (smtcr_locs T).
  { rewrite fseparate_disj /disj fdisjoint_sym.
    exact: hd3. }
  have vc' : ValidCode (pi ∙ LA) (open_pre.I_prefix T) (pi ∙ c)
    := mcode_valid (f := pi) vc.
  have hdF : disj (pi ∙ (open_pre.canonical_forger T LA c vc : nom_package))
      (open_pre.G_open_pre T encode target_class p ts true : nom_package).
  { rewrite -fseparate_disj.
    exact: hopen. }
  rewrite (open_pre.canonical_advantage T encode target_class p ts LA c vc).
  rewrite (canon_probability T encode target_class p ts LA c vc true pi hdF).
  rewrite (open_pre_success_event T encode target_class p ts (pi ∙ c)).
  have hcore := open_pre_core T encode target_class p ts true (pi ∙ LA) hopen
    (pi ∙ c) vc'.
  have hD : forall b,
      \P_[runmu T encode target_class p ts true (pi ∙ c)]
        (exo_event T encode ts (psi_dec T encode b)) =
      Pr' (dspr.measure T (open_pre_dspr.reduction T target_class p ts LA c vc) ∘
        dspr.DSPR_game T encode target_class p b) true.
  { move=> b.
    rewrite (dspr_probability T encode target_class p ts LA c vc b pi hopen
      hdspr).
    by rewrite (dspr_run_event T encode target_class p ts hts b (pi ∙ LA)
      (pi ∙ c) vc' hopen hdspr). }
  apply: (Order.POrderTheory.le_trans hcore).
  apply: lerD.
  + (* the signed gap is the DSPR gap of the capture reduction *)
    rewrite !hD /dspr.AdvOf /dspr.success_gap.
    exact: lexx.
  + (* the collision term is the SM-TCR advantage of its reduction *)
    apply: ler_wpM2l; first by [].
    rewrite (open_pre_tcr.reduction_advantage T encode target_class p ts LA c
      vc).
    rewrite (tcr_probability T encode target_class p ts LA c vc pi hopen hsm).
    exact: col_chain T encode target_class p ts hts hinj true (pi ∙ LA)
      (pi ∙ c) vc' hopen hdspr hsm.
Qed.
