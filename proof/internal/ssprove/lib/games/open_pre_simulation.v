(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_simulation

    Adaptive composition of the four OpenPRE prefix oracle couplings. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_query games.open_pre_prefix games.open_pre_eval.
From Shrincs Require Import games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma open_pre_dspr_oracles (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T))
    (ts_nonempty : ts != [::]) b :
  eq_up_to_inv (open_pre.I_prefix T) (open_pre_dspr_inv T ts)
    (open_pre.G_open_pre T encode target_class p ts b)
    (link (open_pre_dspr.R_capture T target_class p ts)
      (dspr.DSPR_game T encode target_class p b)).
Proof.
move=> id S U x hx.
rewrite resolve_link.
fmap_invert hx.
- case: x.
  exact: r_open_pre_dspr_query T encode target_class p ts ts_nonempty b.
- case: x.
  exact: r_open_pre_dspr_reveal.
- exact: r_open_pre_dspr_open.
- case: x => t m.
  exact: r_open_pre_dspr_eval.
Qed.

Lemma r_open_pre_dspr_prefix (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T))
    (ts_nonempty : ts != [::]) b LA (U : choice_type) (c : raw_code U)
    (vc : ValidCode LA (open_pre.I_prefix T) c) :
  fseparate LA (open_pre.locations T) ->
  fseparate LA (dspr.locations T) ->
  ⊢ ⦃ fun '(h0, h1) => open_pre_dspr_inv T ts (h0, h1) ⦄
    code_link c (open_pre.G_open_pre T encode target_class p ts b)
  ≈ code_link (code_link c (open_pre_dspr.R_capture T target_class p ts))
      (dspr.DSPR_game T encode target_class p b)
  ⦃ fun '(x, h0) '(y, h1) => x = y /\ open_pre_dspr_inv T ts (h0, h1) ⦄.
Proof.
move=> hopen hdspr.
have hi : INV LA (open_pre_dspr_inv T ts).
{ eapply INV'_to_INV.
  - exact: (inv_INV' (Invariant := open_pre_dspr_invariant T ts)).
  - exact: hopen.
  - by fmap_solve. }
have horacles := open_pre_dspr_oracles T encode target_class p ts ts_nonempty b.
rewrite code_link_assoc.
elim: vc => [v|o x k ho hk ih|l k hl hk ih|l v k hl hk ih|op k hk ih].
- cbn [code_link].
  apply r_ret.
  by move=> h0 h1 h; split.
- cbn [code_link].
  eapply r_bind.
  + destruct o as [id [S V]].
    exact: horacles id S V x ho.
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
