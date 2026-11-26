(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.base

    The baseline of the UD ladder is the filtered stateless endpoint: the
    hybrid [0] with a view filter [V] is the filtered game of the filter that
    applies [V] to the baseline view of the keys. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs.internal.ssprove.slh Require Import params model.xmss model.hypertree
  bridge.model bridge.table games sampling.filter sampling.hop sampling.hop_resolve sampling.rhl_eq
  ud.model ud.games ud.resolve.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  slh_model_root slh_model_sign ud_root.

Definition slh_view_K (V : slh_view_filter) : slh_filter :=
  fun keys pk cm sg => V (slh_ud_view 0 keys pk.1) pk cm sg.

Lemma ud_model_sign_empty keys pk cm R :
  slh_ud_model_sign 0 keys pk cm R = slh_model_sign keys pk cm R.
Proof.
Local Transparent slh_model_sign.
rewrite /slh_ud_model_sign /slh_model_sign.
case: (slh_dsa_digest_message _ _ _ _) => [[md tree] leaf].
cbv iota beta zeta.
by rewrite ud_hypertree_sign_empty.
Qed.
Local Opaque slh_model_sign.

Lemma ud_model_sign_fun : slh_ud_model_sign 0 = slh_model_sign.
Proof.
apply: boolp.funext => keys; apply: boolp.funext => pk.
apply: boolp.funext => cm; apply: boolp.funext => R.
exact: ud_model_sign_empty.
Qed.

Lemma ud_sign_body_empty hedged q_s cm :
  slh_ud_sign_body 0 hedged q_s cm = slh_sign_body hedged q_s cm.
Proof.
rewrite /slh_ud_sign_body ud_model_sign_fun.
reflexivity.
Qed.

Lemma ud_schedule_zero : slh_ud_schedule 0 = [::].
Proof. by []. Qed.

Definition gen_body_gen (sch : seq shrincs_slh_secret_address)
    (rootf : bytes 16 -> shrincs_slh_secret_table -> bytes 16) :
    raw_code slh_public_key :=
  st ← get slh_state_loc ;;
  #assert ~~ isSome st ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  pp ← dBytes 16 ;;
  keys ← slh_sample_keys sch ;;
  let pk := (pp, rootf pp keys) in
  #put slh_state_loc := Some (keys, pk) ;;
  ret pk.

Lemma ud_gen_body_empty : slh_ud_gen_body 0 = slh_gen_body.
Proof.
have e1 : slh_gen_body = gen_body_gen slh_secret_schedule
  (fun pp keys => slh_model_root pp keys) := erefl.
have e2 : slh_ud_gen_body 0 = gen_body_gen (slh_secret_schedule ++ slh_ud_schedule 0)
  (fun pp keys => ud_root 0 (ud_lookup keys) keys pp) := erefl.
have e3 : (fun pp keys => ud_root 0 (ud_lookup keys) keys pp) =
    (fun pp keys => slh_model_root pp keys).
{ apply: boolp.funext => pp; apply: boolp.funext => keys.
  exact: ud_root_empty. }
have hsch : slh_secret_schedule ++ slh_ud_schedule 0 = slh_secret_schedule
  by rewrite ud_schedule_zero cats0.
rewrite e1 e2.
exact: (congr2 gen_body_gen hsch e3).
Qed.

Local Transparent slh_filtered_check slh_ud_check.

Lemma ud_check_empty V c :
  slh_ud_check 0 V c = slh_filtered_check (slh_view_K V) c.
Proof. by []. Qed.

Unset Default Goal Selector.
Lemma slh_ud_base_perfect hedged q_s V :
  perfect slh_interface (slh_filtered_game hedged q_s (slh_view_K V))
    (slh_ud_game hedged q_s 0 V).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (fun '(h0, h1) => h0 = h1)).
- ssprove_invariant.
- move=> id S T x hin.
  rewrite /slh_interface in hin.
  fmap_invert hin.
  + case: x.
    apply: (rhl_eq_l _ _ _ _ _ (slh_gen_resolve hedged q_s (slh_view_K V))).
    apply: (rhl_eq_r _ _ _ _ _ (slh_ud_game_gen hedged q_s 0 V)).
    rewrite ud_gen_body_empty.
    eapply rpost_weaken_rule; first apply rreflexivity_rule.
    by move=> [a h0] [b h1] [= -> ->].
  + apply: (rhl_eq_l _ _ _ _ _ (slh_sign_resolve hedged q_s (slh_view_K V) x)).
    apply: (rhl_eq_r _ _ _ _ _ (slh_ud_game_sign hedged q_s 0 V x)).
    rewrite ud_sign_body_empty.
    eapply rpost_weaken_rule; first apply rreflexivity_rule.
    by move=> [a h0] [b h1] [= -> ->].
  + apply: (rhl_eq_l _ _ _ _ _ (slh_check_resolve hedged q_s (slh_view_K V) x)).
    apply: (rhl_eq_r _ _ _ _ _ (slh_ud_game_check hedged q_s 0 V x)).
    rewrite ud_check_empty.
    eapply rpost_weaken_rule; first apply rreflexivity_rule.
    by move=> [a h0] [b h1] [= -> ->].
Qed.
Set Default Goal Selector "!".
