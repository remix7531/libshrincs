(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.tcr_prefix

    The DSPR prefix oracles against the SM-TCR game under the message
    encoding: two games that keep one table of committed targets. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre toolkit.relational_rules chain.ud.
From Shrincs Require Import games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma r_assertD_lhs_fact {A : choice_type} {B : choiceType} {pre : precond}
    {post : postcond A B} (b : bool) (k : b = true -> raw_code A)
    (c : raw_code B) :
  (forall s, pre s -> b = true) ->
  (forall h : b = true, ⊢ ⦃ pre ⦄ k h ≈ c ⦃ post ⦄) ->
  ⊢ ⦃ pre ⦄ assertD b k ≈ c ⦃ post ⦄.
Proof.
move=> hb hk.
case: b k hb hk => k hb hk.
- exact: hk erefl.
- apply rpre_hypothesis_rule => s0 s1 hp.
  by have := hb (s0, s1) hp.
Qed.

Section TcrPrefix.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat).

Definition smtcr_locs : Locations :=
  [fmap smtcr.tcr_pp_loc T; smtcr.tcr_tgts_loc T; smtcr.tcr_tws_loc T;
    smtcr.tcr_rev_loc].

Definition t1_private : Locations :=
  unionm (dspr.locations T) smtcr_locs.

Definition t1_inv : precond := fun '(h0, h1) =>
  heap_ignore t1_private (h0, h1) /\
  get_heap h0 (dspr.pp_loc T) = get_heap h1 (smtcr.tcr_pp_loc T) /\
  get_heap h0 (dspr.tweaks_loc T) = get_heap h1 (smtcr.tcr_tws_loc T) /\
  get_heap h0 dspr.revealed_loc = get_heap h1 smtcr.tcr_rev_loc /\
  (forall j, getm (get_heap h1 (smtcr.tcr_tgts_loc T)) j =
    omap (fun tx => (tx.1, encode tx.2))
      (getm (get_heap h0 (dspr.targets_loc T)) j)) /\
  get_heap h0 dspr.done_loc = false.

Arguments t1_inv : simpl never.

Lemma t1_empty : t1_inv (empty_heap, empty_heap).
Proof.
rewrite /t1_inv /=; split; first exact: heap_ignore_empty.
rewrite !get_empty_heap; do 3 (split; first by []).
split; last by [].
by move=> j.
Qed.

Lemma t1_INV : INV' (dspr.locations T) smtcr_locs t1_inv.
Proof.
move=> h0 h1; split.
- move=> [hh _] l n0 n1.
  apply: hh.
  by rewrite /t1_private domm_union in_fsetU negb_or n0 n1.
- move=> hI l v n0 n1.
  have n : l.1 \notin domm t1_private
    by rewrite /t1_private domm_union in_fsetU negb_or n0 n1.
  case: hI => hh [hp [ht [hr [hg hd]]]].
  have hneq (l' : Location) : fhas t1_private l' -> l'.1 != l.1.
  { move=> hl; apply/negP => /eqP e.
    move: n; rewrite -e.
    by rewrite (fhas_in _ _ hl). }
  split; first exact: (put_pre_cond_heap_ignore l v t1_private h0 h1 hh).
  have e1 : fhas t1_private (dspr.pp_loc T) by rewrite /t1_private; fmap_solve.
  have e2 : fhas t1_private (smtcr.tcr_pp_loc T) by rewrite /t1_private; fmap_solve.
  have e3 : fhas t1_private (dspr.tweaks_loc T) by rewrite /t1_private; fmap_solve.
  have e4 : fhas t1_private (smtcr.tcr_tws_loc T) by rewrite /t1_private; fmap_solve.
  have e5 : fhas t1_private dspr.revealed_loc by rewrite /t1_private; fmap_solve.
  have e6 : fhas t1_private smtcr.tcr_rev_loc by rewrite /t1_private; fmap_solve.
  have e7 : fhas t1_private (dspr.targets_loc T) by rewrite /t1_private; fmap_solve.
  have e8 : fhas t1_private (smtcr.tcr_tgts_loc T) by rewrite /t1_private; fmap_solve.
  have e9 : fhas t1_private dspr.done_loc by rewrite /t1_private; fmap_solve.
  rewrite !get_set_heap_neq ?hneq //.
Qed.

Ltac t1_gets :=
  rewrite ?get_set_heap_eq ?get_set_heap_neq //.

Lemma t1_priv_in (l : Location) : fhas t1_private l -> l.1 \in domm t1_private.
Proof. exact: fhas_in. Qed.

Lemma t1_set_pp (v : option (th_PP T)) h0 h1 :
  t1_inv (h0, h1) ->
  t1_inv (set_heap h0 (dspr.pp_loc T) v, set_heap h1 (smtcr.tcr_pp_loc T) v).
Proof.
rewrite /t1_inv => [[hh [hp [ht [hr [hg hd]]]]]].
split.
- apply: heap_ignore_set_l.
  + by apply: fhas_in; rewrite /t1_private; fmap_solve.
  + apply: heap_ignore_set_r => //.
    by apply: fhas_in; rewrite /t1_private; fmap_solve.
- split; first by rewrite !get_set_heap_eq.
  split; first by t1_gets.
  split; first by t1_gets.
  split; first by move=> j; t1_gets.
  by t1_gets.
Qed.

Lemma t1_set_rev (v : bool) h0 h1 :
  t1_inv (h0, h1) ->
  t1_inv (set_heap h0 dspr.revealed_loc v, set_heap h1 smtcr.tcr_rev_loc v).
Proof.
rewrite /t1_inv => [[hh [hp [ht [hr [hg hd]]]]]].
split.
- apply: heap_ignore_set_l.
  + by apply: fhas_in; rewrite /t1_private; fmap_solve.
  + apply: heap_ignore_set_r => //.
    by apply: fhas_in; rewrite /t1_private; fmap_solve.
- split; first by t1_gets.
  split; first by t1_gets.
  split; first by rewrite !get_set_heap_eq.
  split; first by move=> j; t1_gets.
  by t1_gets.
Qed.

Local Abbreviation K b := (link (open_pre_tcr.R_prefix T encode)
  (smtcr.SMTCR_game T target_class p b)).

Lemma r_t1_getpp b :
  ⊢ ⦃ fun '(h0, h1) => t1_inv (h0, h1) ⦄
    resolve (dspr.DSPR_game T encode target_class p b)
      (mkopsig dspr.DGETPP 'unit (th_PP T)) tt
  ≈ resolve (K b) (mkopsig dspr.DGETPP 'unit (th_PP T)) tt
  ⦃ fun '(x, h0) '(y, h1) => x = y /\ t1_inv (h0, h1) ⦄.
Proof.
simplify_linking.
eapply r_get_remember_lhs => done.
apply: r_assertD_lhs_fact.
- move=> [h0 h1] [hpre hrem].
  move: hpre; rewrite /t1_inv => [[_ [_ [_ [_ [_ hd]]]]]].
  move: hrem; rewrite /rem_lhs /= => hr.
  by rewrite -hr hd.
- move=> hd.
  eapply r_get_remember_lhs => ppl.
  eapply r_get_remember_rhs => ppr.
  apply rpre_hypothesis_rule => h0 h1 [[[hpre hrd] hrl] hrr].
  have hpp : ppl = ppr.
  { move: hpre; rewrite /t1_inv => [[_ [hp _]]].
    move: hrl hrr; rewrite /rem_lhs /rem_rhs /= => hl hr.
    by rewrite -hl -hr. }
  subst ppr.
  eapply (rpre_weaken_rule (fun '(s0, s1) => s0 = h0 /\ s1 = h1));
    last by move=> s0 s1 /= [-> ->].
  case: ppl hrl hrr => [pp|] hrl hrr.
  - cbn [bind].
    eapply r_put_lhs with (pre := fun '(s0, s1) => s0 = h0 /\ s1 = h1).
    eapply r_put_rhs.
    apply r_ret.
    move=> s0 s1 hs.
    case: hs => s1' [[s0' [[-> ->] ->]] ->].
    split; first by [].
    exact: t1_set_rev true h0 h1 hpre.
  - rewrite !bind_assoc.
    eapply r_scheme_bind; first exact: prog_valid.
    move=> pp.
    eapply r_put_lhs with (pre := fun '(s0, s1) => s0 = h0 /\ s1 = h1).
    eapply r_put_rhs.
    eapply r_put_lhs.
    eapply r_put_rhs.
    apply r_ret.
    move=> s0 s1 hs.
    case: hs => s1a [[s0a [[s1b [[s0b [[-> ->] ->]] ->]] ->]] ->].
    split; first by [].
    exact: t1_set_rev true _ _ (t1_set_pp (Some pp) h0 h1 hpre).
Qed.

Definition tcr_get_pp : raw_code (th_PP T) :=
  ppo ← get (smtcr.tcr_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None => pp ← th_dPP T ;; #put (smtcr.tcr_pp_loc T) := Some pp ;; ret pp
  end.

Lemma r_t1_pp :
  ⊢ ⦃ fun '(h0, h1) => t1_inv (h0, h1) ⦄
    dspr.get_pp T ≈ tcr_get_pp
  ⦃ fun '(x, h0) '(y, h1) => x = y /\ t1_inv (h0, h1) ⦄.
Proof.
rewrite /dspr.get_pp /tcr_get_pp.
eapply r_get_remember_lhs => ppl.
eapply r_get_remember_rhs => ppr.
apply rpre_hypothesis_rule => h0 h1 [[hpre hrl] hrr].
have hpp : ppl = ppr.
{ move: hpre; rewrite /t1_inv => [[_ [hp _]]].
  move: hrl hrr; rewrite /rem_lhs /rem_rhs /= => hl hr.
  by rewrite -hl -hr. }
subst ppr.
eapply (rpre_weaken_rule (fun '(s0, s1) => s0 = h0 /\ s1 = h1));
  last by move=> s0 s1 /= [-> ->].
case: ppl hrl hrr => [pp|] hrl hrr.
- apply r_ret.
  by move=> s0 s1 [-> ->].
- eapply r_scheme_bind; first exact: prog_valid.
  move=> pp.
  eapply r_put_lhs with (pre := fun '(s0, s1) => s0 = h0 /\ s1 = h1).
  eapply r_put_rhs.
  apply r_ret.
  move=> s0 s1 hs.
  case: hs => s1a [[s0a [[-> ->] ->]] ->].
  split; first by [].
  exact: t1_set_pp (Some pp) h0 h1 hpre.
Qed.

Lemma r_t1_eval b t m :
  ⊢ ⦃ fun '(h0, h1) => t1_inv (h0, h1) ⦄
    resolve (dspr.DSPR_game T encode target_class p b)
      (mkopsig EVAL (th_T T × th_M T) (th_N T)) (t, m)
  ≈ resolve (K b) (mkopsig EVAL (th_T T × th_M T) (th_N T)) (t, m)
  ⦃ fun '(x, h0) '(y, h1) => x = y /\ t1_inv (h0, h1) ⦄.
Proof.
simplify_linking.
eapply r_get_remember_lhs => done.
apply: r_assertD_lhs_fact.
- move=> [h0 h1] [hpre hrem].
  move: hpre; rewrite /t1_inv => [[_ [_ [_ [_ [_ hd]]]]]].
  move: hrem; rewrite /rem_lhs /= => hr.
  by rewrite -hr hd.
- move=> hd.
  eapply (rpre_weaken_rule (fun '(s0, s1) => t1_inv (s0, s1)));
    last by move=> s0 s1 [h _].
  eapply r_transR; first apply r_bind_assertD_sym.
  ssprove_sync => hclass.
  rewrite /dspr.get_pp bind_ret.
  change (⊢ ⦃ fun '(s0, s1) => t1_inv (s0, s1) ⦄
    (pp ← dspr.get_pp T ;; ret (th_eval T pp t m))
    ≈ (pp ← tcr_get_pp ;; ret (th_eval T pp t m))
    ⦃ fun '(x, h0) '(y, h1) => x = y /\ t1_inv (h0, h1) ⦄).
  eapply r_bind; first exact: r_t1_pp.
  move=> x y.
  apply rpre_hypothesis_rule => h0 h1 [-> hI].
  apply r_ret => s0 s1 /= [-> ->].
  by split.
Qed.

Lemma t1_set_query (t : th_T T) (x : dspr.node) h0 h1 :
  t1_inv (h0, h1) ->
  t1_inv
    (set_heap (set_heap h0 (dspr.targets_loc T)
        (setm (get_heap h0 (dspr.targets_loc T))
          (size (get_heap h0 (dspr.tweaks_loc T))) (t, x)))
      (dspr.tweaks_loc T) (rcons (get_heap h0 (dspr.tweaks_loc T)) t),
     set_heap (set_heap h1 (smtcr.tcr_tgts_loc T)
        (setm (get_heap h1 (smtcr.tcr_tgts_loc T))
          (size (get_heap h1 (smtcr.tcr_tws_loc T))) (t, encode x)))
      (smtcr.tcr_tws_loc T) (rcons (get_heap h1 (smtcr.tcr_tws_loc T)) t)).
Proof.
move=> hI.
move: hI; rewrite /t1_inv => [[hh [hp [ht [hr [hg hd]]]]]].
rewrite /t1_inv; split.
- apply: heap_ignore_set_l; first by apply: fhas_in; rewrite /t1_private; fmap_solve.
  apply: heap_ignore_set_l; first by apply: fhas_in; rewrite /t1_private; fmap_solve.
  apply: heap_ignore_set_r; first by apply: fhas_in; rewrite /t1_private; fmap_solve.
  apply: heap_ignore_set_r; first by apply: fhas_in; rewrite /t1_private; fmap_solve.
  exact: hh.
- split; first by t1_gets.
  split; first by rewrite !get_set_heap_eq ht.
  split; first by t1_gets.
  split.
  + move=> j.
    rewrite get_set_heap_neq // get_set_heap_eq.
    rewrite [get_heap (set_heap _ _ _) (dspr.targets_loc T)]get_set_heap_neq //.
    rewrite get_set_heap_eq.
    rewrite -ht !setmE.
    case: (j =P size (get_heap h0 (dspr.tweaks_loc T))) => [_|ne].
    * by rewrite /=.
    * exact: hg.
  + by t1_gets.
Qed.

Lemma r_t1_query b t x :
  ⊢ ⦃ fun '(h0, h1) => t1_inv (h0, h1) ⦄
    resolve (dspr.DSPR_game T encode target_class p b)
      (mkopsig dspr.DQUERY (th_T T × dspr.node) (th_N T)) (t, x)
  ≈ resolve (K b) (mkopsig dspr.DQUERY (th_T T × dspr.node) (th_N T)) (t, x)
  ⦃ fun '(y, h0) '(z, h1) => y = z /\ t1_inv (h0, h1) ⦄.
Proof.
simplify_linking.
eapply r_get_remember_lhs => done.
apply: r_assertD_lhs_fact.
- move=> [h0 h1] [hpre hrem].
  move: hpre; rewrite /t1_inv => [[_ [_ [_ [_ [_ hd]]]]]].
  move: hrem; rewrite /rem_lhs /= => hr.
  by rewrite -hr hd.
- move=> hd.
  eapply (rpre_weaken_rule (fun '(s0, s1) => t1_inv (s0, s1)));
    last by move=> s0 s1 [h _].
  eapply r_transR; first apply r_bind_assertD_sym.
  ssprove_sync => htc.
  rewrite bind_ret.
  eapply r_get_remember_lhs => r0.
  eapply r_get_remember_rhs => r1.
  apply rpre_hypothesis_rule => h0 h1 [[hpre hl] hr].
  have hI : t1_inv (h0, h1) by exact: hpre.
  have e1 : r0 = r1.
  { move: hI; rewrite /t1_inv => [[_ [_ [_ [hrv _]]]]].
    move: hl hr; rewrite /rem_lhs /rem_rhs /= => hl hr.
    by rewrite -hl -hr. }
  subst r1.
  eapply (rpre_weaken_rule (fun '(s0, s1) => s0 = h0 /\ s1 = h1));
    last by move=> s0 s1 /= [-> ->].
  ssprove_sync => hrev.
  eapply (r_get_remember_lhs (dspr.tweaks_loc T) _ _
    (fun '(s0, s1) => s0 = h0 /\ s1 = h1)) => w0.
  eapply (r_get_remember_rhs (smtcr.tcr_tws_loc T) _ _
    (fun '(s0, s1) => (s0 = h0 /\ s1 = h1) /\ rem_lhs (dspr.tweaks_loc T) w0 (s0, s1))) => w1.
  apply rpre_hypothesis_rule => h0' h1' [[hpre' hl'] hr'].
  case: hpre' => /= e0 e1; subst h0' h1'.
  have ew : w0 = w1.
  { move: hI; rewrite /t1_inv => [[_ [_ [hw _]]]].
    move: hl' hr'; rewrite /rem_lhs /rem_rhs /= => hl' hr'.
    by rewrite -hl' -hr'. }
  subst w1.
  eapply (rpre_weaken_rule (fun '(s0, s1) => s0 = h0 /\ s1 = h1));
    last by move=> s0 s1 /= [-> ->].
  ssprove_sync => hsz.
  ssprove_sync => hmem.
  eapply (r_get_remember_lhs (dspr.targets_loc T) _ _
    (fun '(s0, s1) => s0 = h0 /\ s1 = h1)) => g0.
  eapply (r_get_remember_rhs (smtcr.tcr_tgts_loc T) _ _
    (fun '(s0, s1) => (s0 = h0 /\ s1 = h1) /\ rem_lhs (dspr.targets_loc T) g0 (s0, s1))) => g1.
  apply rpre_hypothesis_rule => h0' h1' [[hpre' hl''] hr''].
  case: hpre' => /= e0 e1; subst h0' h1'.
  eapply (rpre_weaken_rule (fun '(s0, s1) => s0 = h0 /\ s1 = h1));
    last by move=> s0 s1 /= [-> ->].
  eapply r_put_lhs with (pre := fun '(s0, s1) => s0 = h0 /\ s1 = h1).
  eapply r_put_rhs.
  eapply r_put_lhs.
  eapply r_put_rhs.
  eapply (rpre_weaken_rule (fun '(s0, s1) => t1_inv (s0, s1))).
  - change (⊢ ⦃ fun '(s0, s1) => t1_inv (s0, s1) ⦄
      (pp ← dspr.get_pp T ;; ret (th_eval T pp t (encode x)))
      ≈ (pp ← tcr_get_pp ;; ret (th_eval T pp t (encode x)))
      ⦃ fun '(y, h0) '(z, h1) => y = z /\ t1_inv (h0, h1) ⦄).
    eapply r_bind; first exact: r_t1_pp.
    move=> a c.
    apply rpre_hypothesis_rule => h0' h1' [-> hI'].
    apply r_ret => s0 s1 /= [-> ->].
    by split.
  - move=> s0 s1 hs.
    case: hs => s1a [[s0a [[s1b [[s0b [[-> ->] ->]] ->]] ->]] ->].
    have hq := t1_set_query t x h0 h1 hI.
    move: hl' hr' hl'' hr''; rewrite /rem_lhs /rem_rhs /=.
    move=> hl' hr' hl'' hr''.
    by rewrite hl' hl'' hr' hr'' in hq.
Qed.

Lemma t1_eq_up_to_inv b :
  eq_up_to_inv (dspr.I_DSPR_prefix T) t1_inv
    (dspr.DSPR_game T encode target_class p b) (K b).
Proof.
move=> id S U x hx.
fmap_invert hx.
- case: x => t x'.
  exact: r_t1_query b t x'.
- case: x.
  exact: r_t1_getpp b.
- case: x => t m.
  exact: r_t1_eval b t m.
Qed.

Lemma t1_prefix_link b (LA : Locations) (V : choice_type) (c : raw_code V)
    (vc : ValidCode LA (dspr.I_DSPR_prefix T) c) :
  fseparate LA (dspr.locations T) -> fseparate LA smtcr_locs ->
  ⊢ ⦃ fun '(h0, h1) => t1_inv (h0, h1) ⦄
    code_link c (dspr.DSPR_game T encode target_class p b)
  ≈ code_link c (K b)
  ⦃ fun '(x, h0) '(y, h1) => x = y /\ t1_inv (h0, h1) ⦄.
Proof.
move=> hs0 hs1.
have hi : INV LA t1_inv := INV'_to_INV LA _ _ t1_inv (t1_INV) hs0 hs1.
have horacles := t1_eq_up_to_inv b.
elim: vc => [v|o x k ho hk ih|l k hl hk ih|l v k hl hk ih|op k hk ih].
- cbn [code_link].
  apply r_ret.
  by move=> h0 h1 h; split.
- cbn [code_link].
  eapply r_bind.
  + destruct o as [id [S U]].
    exact: horacles id S U x ho.
  + move=> x0 x1.
    apply rpre_hypothesis_rule => h0 h1 [he hpre].
    subst x1.
    eapply rpre_weaken_rule; first exact: ih.
    by move=> h0' h1' /= [-> ->].
- cbn [code_link].
  eapply (rsame_head_cmd_alt (cmd_get l)).
  + apply cmd_get_preserve_pre.
    move=> h0 h1 hpre.
    exact: (hi h0 h1).1 hpre l hl.
  + exact: ih.
- cbn [code_link].
  eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _) (cmd_put l v)).
  + apply cmd_put_preserve_pre.
    move=> h0 h1 hpre.
    exact: (hi h0 h1).2 hpre l v hl.
  + move=> [].
    exact: ih.
- cbn [code_link].
  eapply (rsame_head_cmd_alt (cmd_sample op)).
  + exact: cmd_sample_preserve_pre.
  + exact: ih.
Qed.

End TcrPrefix.
