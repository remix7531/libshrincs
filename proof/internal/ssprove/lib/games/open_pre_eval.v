(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_eval

    Outside-class evaluation preserves the static OpenPRE simulation,
    including evaluations that sample the seed before commitment. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_coupling toolkit.relational_rules chain.ud.
From Shrincs Require Import games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma r_open_pre_dspr_eval (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)) b t m :
  ⊢ ⦃ fun '(h0, h1) => open_pre_dspr_inv T ts (h0, h1) ⦄
    resolve (open_pre.G_open_pre T encode target_class p ts b)
      (mkopsig EVAL (th_T T × th_M T) (th_N T)) (t, m)
  ≈ code_link
      (resolve (open_pre_dspr.R_capture T target_class p ts)
        (mkopsig EVAL (th_T T × th_M T) (th_N T)) (t, m))
      (dspr.DSPR_game T encode target_class p b)
  ⦃ fun '(x, h0) '(y, h1) => x = y /\ open_pre_dspr_inv T ts (h0, h1) ⦄.
Proof.
simplify_linking.
rewrite /open_pre_dspr_inv /open_pre_dspr_private.
ssprove_sync => done.
rewrite code_link_assertD.
ssprove_sync => hdone.
simplify_linking.
eapply r_get_rhs_known with (v := false).
- move=> h0 h1 h.
  do 5 (case: h => h _).
  case: h => _ h.
  exact: esym h.
- rewrite bind_ret.
  cbn [negb assertD].
  ssprove_sync => hclass.
  eapply r_get_remember_lhs => ppo.
  eapply r_get_rhs_known with (v := ppo).
  + move=> h0 h1 [hpre hp].
    do 9 (case: hpre => hpre _).
    case: hpre => _ hseed.
    change (get_heap h0 (open_pre.pp_loc T) =
      get_heap h1 (dspr.pp_loc T)) in hseed.
    by rewrite -hseed.
  + case: ppo => [pp|].
    * cbn [bind].
      apply r_ret.
      by move=> h0 h1 [hpre hp]; split.
    * rewrite !bind_assoc.
      eapply r_scheme_bind; first exact: prog_valid.
      move=> pp.
      eapply r_put_lhs with (pre := fun '(h0, h1) =>
        open_pre_dspr_inv T ts (h0, h1) /\
        get_heap h0 (open_pre.pp_loc T) = None).
      apply r_put_rhs.
      apply r_ret.
      move=> h0 h1 [s1 [[s0 [[hpre hp] ->]] ->]].
      split; first reflexivity.
      apply: (open_pre_dspr_inv_seed T ts s0 s1 pp hpre).
      have hready := hpre.
      do 4 (case: hready => hready _).
      case: hready => _ hready.
      change (get_heap s0 open_pre.initialized_loc ->
        isSome (get_heap s0 (open_pre.pp_loc T))) in hready.
      case hi: (get_heap s0 open_pre.initialized_loc) => //.
      have h := hready hi.
      by rewrite hp in h.
Qed.
