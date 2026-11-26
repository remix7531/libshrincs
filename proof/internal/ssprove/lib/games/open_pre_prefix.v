(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_prefix

    Adaptive prefix simulation for the static OpenPRE reduction. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_coupling toolkit.relational_rules.
From Shrincs Require Import games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma r_open_pre_dspr_open (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)) b j :
  ⊢ ⦃ fun '(h0, h1) => open_pre_dspr_inv T ts (h0, h1) ⦄
    resolve (open_pre.G_open_pre T encode target_class p ts b)
      (mkopsig open_pre.OOPEN 'nat dspr.node) j
  ≈ code_link
      (resolve (open_pre_dspr.R_capture T target_class p ts)
        (mkopsig open_pre.OOPEN 'nat dspr.node) j)
      (dspr.DSPR_game T encode target_class p b)
  ⦃ fun '(x, h0) '(y, h1) => x = y /\ open_pre_dspr_inv T ts (h0, h1) ⦄.
Proof.
rewrite open_pre_dspr_open_exact.
simplify_linking.
rewrite /open_pre_dspr_inv /open_pre_dspr_private.
ssprove_sync => done.
ssprove_sync => hdone.
ssprove_sync => initialized.
ssprove_sync => hinitialized.
ssprove_sync => revealed.
ssprove_sync => hrevealed.
ssprove_sync => xs.
case: (open_pre.target_at T ts xs j) => [[t x]|].
- ssprove_sync => opened.
  ssprove_sync.
  by apply r_ret.
- apply r_fail.
Qed.

Lemma open_pre_dspr_inv_reveal (T : thf) ts h0 h1 pp :
  open_pre_dspr_inv T ts (h0, h1) ->
  get_heap h0 open_pre.initialized_loc = true ->
  get_heap h0 (open_pre.pp_loc T) = Some pp ->
  open_pre_dspr_inv T ts
    (set_heap h0 open_pre.revealed_loc true,
     set_heap (set_heap (set_heap h1 dspr.revealed_loc true)
       (open_pre.pp_loc T) (Some pp)) open_pre.revealed_loc true).
Proof.
move=> [[[[[[[[[[hh hp] ht] hw] hr] hd] hi] hlocal] hd0] hsize] hrevi] hin hpp.
change (get_heap h0 (open_pre.pp_loc T) = get_heap h1 (dspr.pp_loc T)) in hp.
have hf : heap_ignore (open_pre_dspr_private T)
  (h0, set_heap (set_heap h1 dspr.revealed_loc true)
    (open_pre.pp_loc T) (Some pp)).
{ eapply heap_ignore_set_r.
  - by rewrite /open_pre_dspr_private !domm_set !in_fsetU !in_fset1 eqxx.
  - eapply heap_ignore_set_r.
    + by rewrite /open_pre_dspr_private !domm_set !in_fsetU !in_fset1
        !eqxx ?orbT.
    + exact: hh. }
have hf' := put_pre_cond_heap_ignore open_pre.revealed_loc true
  (open_pre_dspr_private T) _ _ hf.
rewrite /open_pre_dspr_inv.
repeat split.
all: try exact: hf'.
all: rewrite /rel_app /get_side /=.
all: rewrite ?get_set_heap_eq.
all: try by rewrite !get_set_heap_neq //.
- rewrite (get_set_heap_neq _ open_pre.revealed_loc _ dspr.revealed_loc) //.
  rewrite (get_set_heap_neq _ (open_pre.pp_loc T) _ dspr.revealed_loc) //.
  by rewrite get_set_heap_eq.
- rewrite (get_set_heap_neq _ open_pre.revealed_loc _ (open_pre.pp_loc T)) //.
  rewrite get_set_heap_eq !get_set_heap_neq //.
  by rewrite -hp hpp.
Qed.

Lemma r_open_pre_dspr_reveal (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)) b :
  ⊢ ⦃ fun '(h0, h1) => open_pre_dspr_inv T ts (h0, h1) ⦄
    resolve (open_pre.G_open_pre T encode target_class p ts b)
      (mkopsig open_pre.OREVEAL 'unit (th_PP T)) tt
  ≈ code_link
      (resolve (open_pre_dspr.R_capture T target_class p ts)
        (mkopsig open_pre.OREVEAL 'unit (th_PP T)) tt)
      (dspr.DSPR_game T encode target_class p b)
  ⦃ fun '(x, h0) '(y, h1) => x = y /\ open_pre_dspr_inv T ts (h0, h1) ⦄.
Proof.
simplify_linking.
rewrite /open_pre_dspr_inv /open_pre_dspr_private.
ssprove_sync => done.
rewrite code_link_assertD.
ssprove_sync => hdone.
cbn [code_link].
eapply @r_get_vs_get_remember_lhs.
-
move=> [h0 h1] h.
do 10 (case: h => h _).
apply: h.
by fmap_solve.
-
move=> initialized.
rewrite code_link_assertD.
ssprove_sync => hinitialized.
eapply r_get_remember_lhs => ppo.
case: ppo => [pp|].
+
cbn [bind].
simplify_linking.
eapply r_pr_code_rhs_state with
      (c1' := ret pp)
      (f := fun h => set_heap (set_heap (set_heap h dspr.revealed_loc true)
        (open_pre.pp_loc T) (Some pp)) open_pre.revealed_loc true)
      (pre' := fun '(h0, h1) => open_pre_dspr_inv T ts
        (set_heap h0 open_pre.revealed_loc true, h1)).
*
move=> h0 h1 [[hpre hin] hp].
have hseed := hpre.
do 9 (case: hseed => hseed _).
case: hseed => _ hseed.
change (get_heap h0 (open_pre.pp_loc T) = get_heap h1 (dspr.pp_loc T)) in hseed.
change (get_heap h0 (open_pre.pp_loc T) = Some pp) in hp.
have hp' : get_heap h1 (dspr.pp_loc T) = Some pp by rewrite -hseed.
have hd := hpre.
do 5 (case: hd => hd _).
case: hd => _ hd.
change (false = get_heap h1 dspr.done_loc) in hd.
rewrite Pr_code_get -hd /= Pr_code_get hp' /= !Pr_code_put !Pr_code_ret.
reflexivity.
*
move=> h0 h1 [[hpre hin] hp].
apply: (open_pre_dspr_inv_reveal T ts h0 h1 pp hpre _ hp).
change (get_heap h0 open_pre.initialized_loc = initialized) in hin.
by rewrite hin hinitialized.
*
eapply r_put_lhs with (pre := fun '(h0, h1) =>
        open_pre_dspr_inv T ts (set_heap h0 open_pre.revealed_loc true, h1)).
apply r_ret.
by move=> h0 h1 [s0 [h ->]]; split.
+
apply rpre_hypothesis_rule => h0 h1 [[hpre hin] hp].
have hready := hpre.
do 4 (case: hready => hready _).
case: hready => _ hready.
change (get_heap h0 open_pre.initialized_loc ->
      isSome (get_heap h0 (open_pre.pp_loc T))) in hready.
change (get_heap h0 open_pre.initialized_loc = initialized) in hin.
change (get_heap h0 (open_pre.pp_loc T) = None) in hp.
have hinit : get_heap h0 open_pre.initialized_loc by rewrite hin hinitialized.
move: (hready hinit).
by rewrite hp.
Qed.
