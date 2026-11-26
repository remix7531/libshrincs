(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_link

    Any adversary code over the prefix of the stateless endpoint behaves the
    same against the cover game and against the simulator over the OpenPRE
    game, up to the invariant of the simulation. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.open_pre.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss bridge.model games bridge.table
  fors.coverage fors.cover fors.sim_keys fors.sim_data fors.sim_sign
  fors.sim_sample fors.sim fors.sim_inv fors.sim_gen fors.sim_open
  sampling.th_form fors.leaf_hop fors.classes fors.sim_sign_rel.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_wots_sched slh_fors_sched slh_fors_ts slh_secret_schedule
  slh_fors_instance_count expn.

Section Link.
Context (acc : slh_acc_fn).

Lemma sim_eq_up_to_inv hedged q_s f :
  eq_up_to_inv slh_prefix sim_inv (slh_cover_game acc hedged q_s f)
    (link (slh_sim hedged q_s) (fors_open_pre true)).
Proof.
move=> id S U x hx.
fmap_invert hx.
- case: x.
  exact: r_sim_gen.
- exact: r_sim_sign.
Qed.

Lemma sim_prefix_link hedged q_s f (LA : Locations) (V : choice_type)
    (c : raw_code V) (vc : ValidCode LA slh_prefix c) :
  fseparate LA slh_cover_locations ->
  fseparate LA (unionm sim_locations (open_pre.locations sim_T)) ->
  ⊢ ⦃ fun '(h0, h1) => sim_inv (h0, h1) ⦄
    code_link c (slh_cover_game acc hedged q_s f)
  ≈ code_link c (link (slh_sim hedged q_s) (fors_open_pre true))
  ⦃ fun '(x, h0) '(y, h1) => x = y /\ sim_inv (h0, h1) ⦄.
Proof.
move=> hs0 hs1.
have hi : INV LA sim_inv := INV'_to_INV LA _ _ sim_inv sim_INV hs0 hs1.
have horacles := sim_eq_up_to_inv hedged q_s f.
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
End Link.
