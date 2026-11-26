(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_run

    The generic OpenPRE bound: the canonical forger's success is bounded by
    the one-sided DSPR gap of its capture reduction plus three times the
    SM-TCR advantage of its collision reduction. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_terminal games.open_pre_simulation
  games.open_pre_probability
  games.defer games.open_pre_defer games.open_pre_average
  games.open_pre_events games.tcr_prefix games.tcr_run games.nominal_bridge
  toolkit.relational_rules.
From Shrincs Require Import games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

(** Events on the final states of two related runs have equal probability. *)
Lemma pr_eq_events (U V : choice_type) (pre : precond) (post : postcond U V)
    (c0 : raw_code U) (c1 : raw_code V) h0 h1
    (A : pred (U * heap)) (B : pred (V * heap)) :
  ⊢ ⦃ pre ⦄ c0 ≈ c1 ⦃ post ⦄ ->
  pre (h0, h1) ->
  (forall x y, post x y -> A x = B y) ->
  \P_[Pr_code c0 h0] A = \P_[Pr_code c1 h1] B.
Proof.
move=> h hp hpost.
have hsem := to_sem_jdg _ _ _ _ h.
have he := RulesStateProb.Pr_eq (A := A) (B := B) pre post (repr c0) (repr c1)
  hsem hp (fun x y hxy => ltac:(by rewrite (hpost x y hxy))).
rewrite /Pr_code /StateTransfThetaDens.thetaFstd
  /SubDistr.SDistr_obligation_2 /=.
rewrite /TransformingLaxMorph.rlmm_from_lmla_obligation_1
  /SubDistr.SDistr_obligation_2
  /OrderEnrichedRelativeAdjunctionsExamples.ToTheS_obligation_1
  /= ?SDistr_rightneutral.
cbn in he.
rewrite /OrderEnrichedRelativeAdjunctionsExamples.ToTheS_obligation_1
  /SubDistr.SDistr_obligation_2 /= ?SDistr_rightneutral.
exact: he.
Qed.

(** A terminal event lower-bounds the success probability of its code. *)
Lemma run_prob_event_le (U : choiceType) (P : raw_code U)
    (Tm : U -> raw_code 'bool) h0 (tev : U * heap -> bool) :
  (forall u h, (tev (u, h))%:R <= dfst (Pr_code (Tm u) h) true) ->
  \P_[Pr_code P h0] tev <= dfst (Pr_code (u ← P ;; Tm u) h0) true.
Proof.
move=> hT.
rewrite Pr_code_bind dfst_dlet_commut dletE /pr.
apply: le_psum.
- move=> [u h]; apply/andP; split.
  + by apply: mulr_ge0; [exact: ler0n | exact: ge0_mu].
  + rewrite /= mulrC; apply: ler_wpM2l; [exact: ge0_mu | exact: hT].
- apply: summable_mu_wgtd => x; apply/andP; split.
  + exact: ge0_mu.
  + exact: le1_mu1.
Qed.

Section RunBit.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)).

(** The prefix of the OpenPRE run does not depend on the bit. *)
Lemma open_pre_prefix_link (LA : Locations) (U : choice_type) (c : raw_code U)
    (vc : ValidCode LA (open_pre.I_prefix T) c) :
  code_link c (open_pre.G_open_pre T encode target_class p ts true) =
  code_link c (open_pre.G_open_pre T encode target_class p ts false).
Proof.
elim: vc => [x|o x k ho vk ih|l k hl vk ih|l x k hl vk ih|op k vk ih] /=.
- reflexivity.
- apply: bind_cong.
  + fmap_invert ho; simplify_linking; reflexivity.
  + apply: functional_extensionality => y.
    exact: ih.
- congr getr.
  apply: functional_extensionality => y.
  exact: ih.
- by rewrite ih.
- congr sampler.
  apply: functional_extensionality => y.
  exact: ih.
Qed.

Lemma chk_run rf b (c : raw_code ('nat × dspr.node)) :
  dfst (Pr_code (candidate ← code_link c
      (open_pre.G_open_pre T encode target_class p ts b) ;;
    chk_code T ts rf candidate) empty_heap) true =
  \P_[runmu T encode target_class p ts b c]
    (exo_event T encode ts (fun s x => rf s.1.1.1 s.1.1.2 x s.1.2)).
Proof.
exact: (run_prob_event _
  (code_link c (open_pre.G_open_pre T encode target_class p ts b))
  (chk_code T ts rf) empty_heap _ (chk_event T encode ts rf)).
Qed.

(** The capture preconditions on the OpenPRE locations. *)
Definition ocap_ok (h : heap) (candidate : nat * dspr.node) : bool :=
  [&& ~~ get_heap h open_pre.done_loc, get_heap h open_pre.initialized_loc,
      get_heap h open_pre.revealed_loc,
      isSome (get_heap h (open_pre.pp_loc T)) &
      candidate.1 \notin get_heap h open_pre.opened_loc].

(** The collision condition on a committed target and the public seed. *)
Definition tev_core (pp_o : option (th_PP T))
    (tg : nat -> option (th_T T * th_M T)) (candidate : nat * dspr.node) :
    bool :=
  match tg candidate.1 with
  | Some (t0, m0) =>
      match pp_o with
      | Some pp => (encode candidate.2 != m0) &&
          (th_eval T pp t0 (encode candidate.2) == th_eval T pp t0 m0)
      | None => false
      end
  | None => false
  end.

(** The collision event read from the DSPR side of the simulation. *)
Definition tev1 (candidate : nat * dspr.node) (h : heap) : bool :=
  ocap_ok h candidate && get_heap h dspr.revealed_loc &&
  tev_core (get_heap h (dspr.pp_loc T))
    (fun j => omap (fun tx => (tx.1, encode tx.2))
      (getm (get_heap h (dspr.targets_loc T)) j)) candidate.

Lemma e0_e1 h0 h1 candidate :
  open_pre_dspr_inv T ts (h0, h1) ->
  (forall x y : dspr.node, encode x = encode y -> x = y) ->
  exo_event T encode ts (psi_col T encode) (candidate, h0) =
  tev1 candidate h1.
Proof.
move=> [[[[[[[[[[hh hp] ht] hw] hr] hd] hi] hlocal] hd0] hsize] hrevi] hinj.
change (get_heap h0 (open_pre.pp_loc T) = get_heap h1 (dspr.pp_loc T)) in hp.
change (forall j, getm (get_heap h1 (dspr.targets_loc T)) j =
  open_pre.target_at T ts (get_heap h0 open_pre.targets_loc) j) in ht.
change (get_heap h0 open_pre.revealed_loc =
  get_heap h1 dspr.revealed_loc) in hr.
have hloc : get_heap h1 open_pre.revealed_loc ->
    get_heap h1 (open_pre.pp_loc T) = get_heap h1 (dspr.pp_loc T) := hlocal.
have hh' : forall l : Location,
    l.1 \notin domm (open_pre_dspr_private T) ->
    get_heap h0 l = get_heap h1 l := hh.
have e_init : get_heap h0 open_pre.initialized_loc =
    get_heap h1 open_pre.initialized_loc.
{ apply: hh'.
  rewrite /open_pre_dspr_private; fmap_solve. }
have e_done : get_heap h0 open_pre.done_loc = get_heap h1 open_pre.done_loc.
{ apply: hh'.
  rewrite /open_pre_dspr_private; fmap_solve. }
have e_rev : get_heap h0 open_pre.revealed_loc =
    get_heap h1 open_pre.revealed_loc.
{ apply: hh'.
  rewrite /open_pre_dspr_private; fmap_solve. }
have e_open : get_heap h0 open_pre.opened_loc =
    get_heap h1 open_pre.opened_loc.
{ apply: hh'.
  rewrite /open_pre_dspr_private; fmap_solve. }
rewrite /tev1 /ocap_ok /exo_event /exo /tev_core /psi_col /=.
rewrite ht -e_done -e_init -e_open -hr -hp.
case hrv: (get_heap h0 open_pre.revealed_loc); last first.
{ rewrite /= ?andbF.
  case: (get_heap h0 (open_pre.pp_loc T)) => [pp|] //.
  case: (open_pre.target_at T ts _ _) => [[t x]|]; by rewrite //= ?andbF. }
have h1rev : get_heap h1 open_pre.revealed_loc = true :=
  etrans (esym e_rev) hrv.
have hl := hloc h1rev.
rewrite hl -hp /=.
case: (get_heap h0 (open_pre.pp_loc T)) => [pp|] //=.
case: (open_pre.target_at T ts _ _) => [[t x]|] //=.
case: (~~ _) => //=.
case: (get_heap h0 open_pre.initialized_loc) => //=.
case: (_ \notin _) => //=.
all: rewrite ?h1rev /vfun /slot_fun /=.
- have hne : (encode candidate.2 != encode x) = (x != candidate.2).
  { apply/idP/idP => /eqP h; apply/eqP => e.
    - apply: h.
      by rewrite e.
    - apply: h.
      exact: hinj. }
  by rewrite hne.
- by [].
- by rewrite andbF.
- by rewrite !andbF.
Qed.

(** The same event read from the SM-TCR side of the simulation. *)
Definition tev2' (candidate : nat * dspr.node) (h : heap) : bool :=
  ocap_ok h candidate && get_heap h smtcr.tcr_rev_loc &&
  tev_core (get_heap h (smtcr.tcr_pp_loc T))
    (getm (get_heap h (smtcr.tcr_tgts_loc T))) candidate.

Lemma e1_e2 h1 h2 candidate :
  t1_inv T encode (h1, h2) ->
  tev1 candidate h1 = tev2' candidate h2.
Proof.
rewrite /t1_inv => -[hh [hp [htw [hr [hg hd]]]]].
have hh' : forall l : Location,
    l.1 \notin domm (t1_private T) -> get_heap h1 l = get_heap h2 l := hh.
have e_init : get_heap h1 open_pre.initialized_loc =
    get_heap h2 open_pre.initialized_loc.
{ apply: hh'.
  rewrite /t1_private /smtcr_locs; fmap_solve. }
have e_done : get_heap h1 open_pre.done_loc = get_heap h2 open_pre.done_loc.
{ apply: hh'.
  rewrite /t1_private /smtcr_locs; fmap_solve. }
have e_rev : get_heap h1 open_pre.revealed_loc =
    get_heap h2 open_pre.revealed_loc.
{ apply: hh'.
  rewrite /t1_private /smtcr_locs; fmap_solve. }
have e_open : get_heap h1 open_pre.opened_loc =
    get_heap h2 open_pre.opened_loc.
{ apply: hh'.
  rewrite /t1_private /smtcr_locs; fmap_solve. }
have e_pp : get_heap h1 (open_pre.pp_loc T) = get_heap h2 (open_pre.pp_loc T).
{ apply: hh'.
  rewrite /t1_private /smtcr_locs; fmap_solve. }
rewrite /tev1 /tev2' /ocap_ok /tev_core /=.
rewrite e_init e_done e_rev e_open e_pp hr -hp (hg candidate.1).
by [].
Qed.

Lemma tev2'_tev2 candidate h :
  tev2' candidate h = tev2 T encode ts candidate h.
Proof.
rewrite /tev2' /tev2 /ocap_ok /ocap_res /tev_core.
case: (get_heap h open_pre.done_loc) => //=.
case: (get_heap h open_pre.initialized_loc) => //=.
case: (get_heap h open_pre.revealed_loc) => //=.
case: (get_heap h (open_pre.pp_loc T)) => [pp|] //=.
case: (candidate.1 \in get_heap h open_pre.opened_loc) => //=.
rewrite /= (get_set_heap_neq _ open_pre.done_loc _ smtcr.tcr_rev_loc) //.
rewrite (get_set_heap_neq _ open_pre.done_loc _ (smtcr.tcr_tgts_loc T)) //.
by rewrite (get_set_heap_neq _ open_pre.done_loc _ (smtcr.tcr_pp_loc T)).
Qed.

Lemma valid_capture_link LA (c : raw_code ('nat × dspr.node))
    (vc : ValidCode LA (open_pre.I_prefix T) c) :
  fseparate LA (open_pre.locations T) ->
  ValidCode (unionm LA (open_pre.locations T)) (dspr.I_DSPR_prefix T)
    (code_link c (open_pre_dspr.R_capture T target_class p ts)).
Proof.
move=> hsep.
have h1 : ValidCode (unionm LA (open_pre.locations T))
    (open_pre_dspr.I_capture T) c.
{ eapply valid_injectLocations; first exact: fsubmapUl.
  eapply valid_injectMap; first exact: open_pre_dspr.prefix_sub.
  exact: vc. }
have h2 : ValidPackage (unionm LA (open_pre.locations T))
    (dspr.I_DSPR_prefix T) (open_pre_dspr.I_capture T)
    (open_pre_dspr.R_capture T target_class p ts).
{ unshelve eapply (valid_package_inject_locations _ _ _ _ _ _
    (pack_valid (open_pre_dspr.R_capture T target_class p ts))).
  apply: fsubmapUr.
  exact: fseparate_compat hsep. }
exact: valid_code_link _ _ _ _ c _ h1 h2.
Qed.

(** The collision event of the OpenPRE run is bounded by the terminal of the
    SM-TCR reduction run, through the two prefix couplings. *)
Lemma col_chain (ts_nonempty : ts != [::])
    (hinj : forall x y : dspr.node, encode x = encode y -> x = y)
    b LA (c : raw_code ('nat × dspr.node))
    (vc : ValidCode LA (open_pre.I_prefix T) c) :
  fseparate LA (open_pre.locations T) ->
  fseparate LA (dspr.locations T) ->
  fseparate LA (smtcr_locs T) ->
  \P_[runmu T encode target_class p ts b c]
    (exo_event T encode ts (psi_col T encode)) <=
  dfst (Pr_code
    (candidate ← code_link
       (code_link c (open_pre_dspr.R_capture T target_class p ts))
       (link (open_pre_tcr.R_prefix T encode)
         (smtcr.SMTCR_game T target_class p b)) ;;
     tcr_term T encode ts candidate) empty_heap) true.
Proof.
move=> hopen hdspr hsm.
have vcap := valid_capture_link LA c vc hopen.
have hod : fseparate (open_pre.locations T) (dspr.locations T)
  by rewrite /open_pre.locations /dspr.locations; fmap_solve.
have hos : fseparate (open_pre.locations T) (smtcr_locs T)
  by rewrite /open_pre.locations /smtcr_locs; fmap_solve.
have hs0 : fseparate (unionm LA (open_pre.locations T)) (dspr.locations T) :=
  fseparateUl _ _ _ hdspr hod.
have hs1 : fseparate (unionm LA (open_pre.locations T)) (smtcr_locs T) :=
  fseparateUl _ _ _ hsm hos.
have e1 := pr_eq_events _ _ _ _ _ _ empty_heap empty_heap
  (exo_event T encode ts (psi_col T encode))
  (fun q => tev1 q.1 q.2)
  (r_open_pre_dspr_prefix T encode target_class p ts ts_nonempty b LA _ c vc
    hopen hdspr)
  (inv_empty (Invariant := open_pre_dspr_invariant T ts))
  ltac:(move=> [x h0] [y h1] /= [-> hinv]; exact: e0_e1 _ _ _ hinv hinj).
have e2 := pr_eq_events _ _ _ _ _ _ empty_heap empty_heap
  (fun q => tev1 q.1 q.2)
  (fun q => tev2' q.1 q.2)
  (t1_prefix_link T encode target_class p b _ _ _ vcap hs0 hs1)
  (t1_empty T encode)
  ltac:(move=> [x h1] [y h2] /= [-> hinv]; exact: e1_e2 _ _ _ hinv).
rewrite /runmu e1 e2.
have e3 := run_prob_event_le _
  (code_link (code_link c (open_pre_dspr.R_capture T target_class p ts))
    (link (open_pre_tcr.R_prefix T encode)
      (smtcr.SMTCR_game T target_class p b)))
  (tcr_term T encode ts) empty_heap
  (fun q => tev2 T encode ts q.1 q.2)
  (fun u h => tcr_term_ge T encode ts u h).
have hfun : (fun q : (nat * dspr.node) * heap => tev2' q.1 q.2) =
    (fun q => tev2 T encode ts q.1 q.2).
{ apply: functional_extensionality => q.
  exact: tev2'_tev2. }
rewrite hfun.
exact: e3.
Qed.

End RunBit.
