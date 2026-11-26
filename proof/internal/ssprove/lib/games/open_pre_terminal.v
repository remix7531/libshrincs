(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_terminal

    Terminal observations of the OpenPRE-to-DSPR simulation. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_simulation toolkit.relational_rules.
From Shrincs Require Import games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition open_pre_dspr_check_body (T : thf)
    (encode : dspr.node -> th_M T) (ts : seq (th_T T)) (b : bool)
    (candidate : nat * dspr.node) : raw_code 'bool :=
  done ← get open_pre.done_loc ;; #assert ~~ done ;;
  initialized ← get open_pre.initialized_loc ;; #assert initialized ;;
  revealed ← get open_pre.revealed_loc ;; #assert revealed ;;
  pp ← getSome (open_pre.pp_loc T) ;;
  xs ← get open_pre.targets_loc ;;
  opened ← get open_pre.opened_loc ;;
  #assert candidate.1 \notin opened ;;
  #put open_pre.done_loc := true ;;
  match open_pre.target_at T ts xs candidate.1 with
  | None => ret false
  | Some (t, x) =>
      let sp := dspr.has_second_preimage T encode pp t x in
      ret (if b then sp == (x != candidate.2) else sp)
  end.

Lemma r_open_pre_dspr_check (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)) b
    (candidate : nat * dspr.node) :
  ⊢ ⦃ fun '(h0, h1) => open_pre_dspr_inv T ts (h0, h1) ⦄
    open_pre_dspr_check_body T encode ts b candidate
  ≈ (out ← code_link
      (resolve (open_pre_dspr.R_capture T target_class p ts)
        (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool))
        candidate)
      (dspr.DSPR_game T encode target_class p b) ;;
     dspr.check_body T encode b out)
  ⦃ fun '(x, _) '(y, _) => x = y ⦄.
Proof.
rewrite /open_pre_dspr_check_body.
simplify_linking.
rewrite /open_pre_dspr_inv /open_pre_dspr_private.
ssprove_sync => done.
rewrite code_link_assertD.
eapply r_transR; first apply r_bind_assertD_sym.
ssprove_sync => hdone.
cbn [code_link bind].
ssprove_sync => initialized.
rewrite code_link_assertD.
eapply r_transR; first apply r_bind_assertD_sym.
ssprove_sync => hinitialized.
cbn [code_link bind].
eapply @r_get_vs_get_remember_lhs.
- move=> [h0 h1] h.
do 10 (case: h => h _).
apply: h.
by fmap_solve.
- move=> revealed.
rewrite code_link_assertD.
eapply r_transR; first apply r_bind_assertD_sym.
ssprove_sync => hrevealed.
cbn [code_link bind].
eapply @r_get_vs_get_remember_lhs.
+ move=> [h0 h1] [hpre hr].
have hh := hpre.
do 10 (case: hh => hh _).
have hp := hpre.
do 9 (case: hp => hp _).
case: hp => _ hp.
have hl := hpre.
do 3 (case: hl => hl _).
case: hl => _ hl.
change (get_heap h1 open_pre.revealed_loc ->
      get_heap h1 (open_pre.pp_loc T) = get_heap h1 (dspr.pp_loc T)) in hl.
change (get_heap h0 open_pre.revealed_loc = revealed) in hr.
have hr1 : get_heap h1 open_pre.revealed_loc.
{ rewrite -(hh open_pre.revealed_loc) //.
- by fmap_solve.
- by rewrite hr hrevealed.
} change (get_heap h0 (open_pre.pp_loc T) =
  get_heap h1 (dspr.pp_loc T)) in hp.
change (get_heap h0 (open_pre.pp_loc T) =
  get_heap h1 (open_pre.pp_loc T)).
by rewrite hp (hl hr1).
+ move=> ppo.
case: ppo => [pp|].
* cbn [isSome assertD getSome].
cbn [code_link bind].
eapply @r_get_vs_get_remember_lhs.
-- move=> [h0 h1] [[hpre hr] hp].
do 10 (case: hpre => hpre _).
apply: hpre.
by fmap_solve.
-- move=> xs.
cbn [code_link bind].
ssprove_sync => opened.
rewrite code_link_assertD.
eapply r_transR; first apply r_bind_assertD_sym.
ssprove_sync => hopened.
cbn [code_link bind].
pose answer := match open_pre.target_at T ts xs candidate.1 with
  | None => false
  | Some (t, x) =>
      if b then dspr.has_second_preimage T encode pp t x == (x != candidate.2)
      else dspr.has_second_preimage T encode pp t x
  end.
eapply r_pr_code_rhs_state with
  (c1' := ret answer)
  (f := fun h => set_heap (set_heap h open_pre.done_loc true) dspr.done_loc true)
  (pre' := fun _ => True).
++ move=> h0 h1 [[[hpre hr] hp] hx].
change (get_heap h0 open_pre.revealed_loc = revealed) in hr.
change (get_heap h0 (open_pre.pp_loc T) = Some pp) in hp.
change (get_heap h0 open_pre.targets_loc = xs) in hx.
have hd := hpre.
do 5 (case: hd => hd _).
case: hd => _ hd.
change (false = get_heap h1 dspr.done_loc) in hd.
have hseed := hpre.
do 9 (case: hseed => hseed _).
case: hseed => _ hseed.
change (get_heap h0 (open_pre.pp_loc T) =
     get_heap h1 (dspr.pp_loc T)) in hseed.
have hp' : get_heap h1 (dspr.pp_loc T) = Some pp by rewrite -hseed.
have hrev := hpre.
do 6 (case: hrev => hrev _).
case: hrev => _ hrev.
change (get_heap h0 open_pre.revealed_loc =
     get_heap h1 dspr.revealed_loc) in hrev.
have hr' : get_heap h1 dspr.revealed_loc = true by rewrite -hrev hr hrevealed.
have ht := hpre.
do 8 (case: ht => ht _).
case: ht => _ ht.
change (forall j, getm (get_heap h1 (dspr.targets_loc T)) j =
     open_pre.target_at T ts (get_heap h0 open_pre.targets_loc) j) in ht.
have ht' : getm (get_heap h1 (dspr.targets_loc T)) candidate.1 =
     open_pre.target_at T ts xs candidate.1 by rewrite ht hx.
rewrite Pr_code_put /answer.
case hat: (open_pre.target_at T ts xs candidate.1) => [[t x]|].
** cbn [code_link bind].
rewrite /dspr.check_body Pr_code_get get_set_heap_neq // -hd /=.
rewrite Pr_code_get get_set_heap_neq // hr' /=.
rewrite Pr_code_get get_set_heap_neq // hp' /=.
rewrite Pr_code_get get_set_heap_neq // Pr_code_put ht' hat !Pr_code_ret.
reflexivity.
** cbn [code_link bind].
rewrite /dspr.check_body Pr_code_get get_set_heap_neq // -hd /=.
rewrite Pr_code_get get_set_heap_neq // hr' /=.
rewrite Pr_code_get get_set_heap_neq // hp' /=.
rewrite Pr_code_get get_set_heap_neq // Pr_code_put ht' hat !Pr_code_ret.
reflexivity.
++ by [].
++ eapply rpre_weaken_rule.
{ eapply r_put_lhs with (pre := fun '(h0, h1) => True).
rewrite /answer.
case: (open_pre.target_at T ts xs candidate.1) => [[t x]|];
    apply r_ret; by [].
} by [].
* rewrite code_link_assertD.
eapply r_transR; first apply r_bind_assertD_sym.
ssprove_sync => hnone.
discriminate hnone.
Qed.
