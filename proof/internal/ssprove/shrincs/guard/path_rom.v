(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.guard.path_rom

    Guards for the concrete full-SHRINCS experiment. Stateful exhaustion is
    refusal, successful or failed grinding retains the consumed successor,
    and stateless signing preserves the counter. Stateless verification uses
    no ROM query; a malformed stateful envelope cannot use that branch. *)

From Shrincs.internal.ssprove.lib Require Import
  prelude guard.common guard.path_rom.
From Shrincs Require Import spec games schemes.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation path_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_forge_no_setup hedged q_s q_h
    (candidate : shrincs_message × shrincs_signature) answer :
  AdvOf (shrincs_eucma_game hedged q_s q_h)
    (guard_calls (FORGE, (shrincs_message × shrincs_signature, 'bool))
      candidate 1 answer) = 0%R.
Proof. exact: ps_forge_no_setup. Qed.

Lemma shrincs_advantage_success hedged q_s q_h LA c vc :
  AdvOf (shrincs_eucma_game hedged q_s q_h) (shrincs_forger hedged LA c vc) =
  Pr' (shrincs_forger hedged LA c vc ∘ shrincs_eucma_game hedged q_s q_h true)%sep true.
Proof. exact: ps_advantage_success. Qed.

Lemma shrincs_stateful_prepare hedged (sk : shrincs_secret) (cm : shrincs_message) :
  (shrincs_sign_prepare hedged sk cm false : raw_code _) =
  ret (fxmss_sf_sign_next sk cm,
    (fxmss_sf_sign_query sk cm, (sk, (cm, (false, None))))).
Proof. reflexivity. Qed.

Lemma shrincs_stateless_prepare hedged (sk : shrincs_secret) (cm : shrincs_message) :
  (shrincs_sign_prepare hedged sk cm true : raw_code _) =
  (opt_rand ← (if hedged then r ← dBytes 16 ;; ret (Some r) else ret None) ;;
   ret (sk, (None, (sk, (cm, (true, opt_rand)))))).
Proof. reflexivity. Qed.

Lemma shrincs_stateful_exhausted hedged (sk : shrincs_secret) (cm : shrincs_message) :
  shrincs_sf_leaf_select (slice sk.1 64 2) sk.2 = None ->
  (shrincs_sign_prepare hedged sk cm false : raw_code _) =
  ret ((sk.1, None), (None, (sk, (cm, (false, None))))).
Proof.
move=> hleaf.
rewrite shrincs_stateful_prepare /fxmss_sf_sign_next /shrincs_sf_consume
  /fxmss_sf_sign_query hleaf.
reflexivity.
Qed.

Lemma shrincs_stateful_refusal sk cm opt_rand :
  shrincs_sign_finish (sk, (cm, (false, opt_rand))) None = None.
Proof. reflexivity. Qed.

Lemma shrincs_stateful_finish sk cm opt_rand md :
  shrincs_sign_finish (sk, (cm, (false, opt_rand))) (Some md) =
  shrincs_sf_sign_with_digest cm.2 cm.1 sk.1 sk.2 md.
Proof. reflexivity. Qed.

Lemma shrincs_stateless_finish sk cm opt_rand md :
  shrincs_sign_finish (sk, (cm, (true, opt_rand))) md =
  shrincs_sign cm.2 cm.1 sk.1 None opt_rand.
Proof. reflexivity. Qed.

Lemma shrincs_stateless_verify_query pk cm rest :
  fxmss_sf_verify_query pk cm (uint U8 FXMSS_HEIGHT :: rest) = None.
Proof.
rewrite /fxmss_sf_verify_query /shrincs_sf_parse eqxx.
reflexivity.
Qed.

Lemma shrincs_stateless_verify_finish pk cm rest :
  shrincs_verify_finish pk cm (uint U8 FXMSS_HEIGHT :: rest) None =
  shrincs_verify cm.2 (uint U8 FXMSS_HEIGHT :: rest) cm.1 pk.
Proof. by rewrite /shrincs_verify_finish eqxx. Qed.

Lemma shrincs_stateful_parse_refusal pk cm indicator rest :
  indicator != uint U8 FXMSS_HEIGHT ->
  fxmss_sf_verify_query pk cm (indicator :: rest) = None ->
  shrincs_verify_finish pk cm (indicator :: rest) None = false.
Proof. by move=> hi _; rewrite /shrincs_verify_finish (negbTE hi). Qed.

Lemma shrincs_empty_signature pk cm md :
  shrincs_verify_finish pk cm [::] md = false.
Proof.
case: md => [md|]; last reflexivity.
rewrite /shrincs_verify_finish /shrincs_sf_verify_with_digest
  /shrincs_sf_recover_with_digest /shrincs_sf_parse.
by case: shrincs_sf_message_domain.
Qed.

(** The persistent successor is visible before digest lookup and grinding;
    the same equation covers both a returned signature and grind refusal. *)
Lemma shrincs_sign_stateful_transition hedged q_s cm h st :
  get_heap h (ps_st_loc (shrincs_rom_scheme hedged)) = Some st ->
  get_heap h ps_done_loc = false ->
  (get_heap h ps_scnt_loc < q_s)%N ->
  fxmss_sf_message_valid cm ->
  Pr_code (sign_body (shrincs_rom_scheme hedged) q_s (cm,false)) h =
  Pr_code
    (md ← optional_lookup (shrincs_rom_scheme hedged)
      (fxmss_sf_sign_query st.1 cm) ;;
     ret (shrincs_sign_finish (st.1, (cm, (false, None))) md))
    (set_heap
      (set_heap (set_heap h ps_scnt_loc (get_heap h ps_scnt_loc).+1)
        (ps_log_loc (shrincs_rom_scheme hedged))
        (cm :: get_heap h (ps_log_loc (shrincs_rom_scheme hedged))))
      (ps_st_loc (shrincs_rom_scheme hedged))
      (Some (fxmss_sf_sign_next st.1 cm, st.2))).
Proof.
move=> hst hd hq hm.
rewrite (ps_sign_transition (shrincs_rom_scheme hedged) q_s (cm,false) h st
  hst hd hq hm).
cbn [ps_sign_prepare shrincs_rom_scheme shrincs_sign_prepare].
rewrite Pr_code_put.
reflexivity.
Qed.
