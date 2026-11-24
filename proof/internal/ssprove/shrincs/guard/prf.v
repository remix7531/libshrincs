(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.guard.prf

    The full post-PRF endpoint preserves the path experiment's abort protocol.
    Replies may be ignored without exposing the terminal game bit through
    failure, and admitted invalid messages still consume and log an attempt. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common toolkit.probability.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment.
From mathcomp Require Import reals.
From mathcomp.experimental_reals Require Import distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_post_prf_gen_only hedged q_s q_h sp n answer :
  AdvOf (shrincs_post_prf_game hedged q_s q_h)
    (guard_calls (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
by rewrite /shrincs_post_prf_game !shrincs_prf_resolve_gen.
Qed.

Lemma shrincs_post_prf_sign_only hedged q_s q_h q n answer :
  AdvOf (shrincs_post_prf_game hedged q_s q_h)
    (guard_calls (mkopsig path_rom.SIGN (shrincs_message × 'bool)
      ('option shrincs_signature)) q n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
by rewrite /shrincs_post_prf_game !shrincs_prf_resolve_sign.
Qed.

Lemma shrincs_post_prf_hash_only hedged q_s q_h x n answer :
  AdvOf (shrincs_post_prf_game hedged q_s q_h)
    (guard_calls (mkopsig path_rom.HASH fxmss_sf_hash_input
      ('option (bytes 32))) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
by rewrite /shrincs_post_prf_game !shrincs_prf_resolve_hash.
Qed.

Lemma shrincs_post_prf_terminal_abort_equiv hedged q_s q_h candidate answer :
  (_ ← resolve (shrincs_post_prf_game hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (shrincs_post_prf_game hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret (answer : bool)).
Proof.
rewrite /shrincs_post_prf_game !shrincs_prf_resolve_forge /shrincs_prf_forge_body.
by rewrite !bind_assoc.
Qed.

Lemma shrincs_prf_sign_no_key randomizer hedged q_s q h :
  get_heap h shrincs_prf_st_loc = None ->
  Pr_code (shrincs_prf_sign_body randomizer hedged q_s q) h = Pr_code fail h.
Proof. by move=> hs; rewrite /shrincs_prf_sign_body Pr_code_get hs. Qed.

Lemma shrincs_prf_sign_budget randomizer hedged q_s q h st :
  get_heap h shrincs_prf_st_loc = Some st ->
  get_heap h path_rom.ps_done_loc = false ->
  (q_s <= get_heap h path_rom.ps_scnt_loc)%N ->
  Pr_code (shrincs_prf_sign_body randomizer hedged q_s q) h = Pr_code fail h.
Proof.
move=> hs hd hc.
by rewrite /shrincs_prf_sign_body Pr_code_get hs Pr_code_get hd
  Pr_code_get ltnNge hc.
Qed.

Lemma shrincs_prf_sign_after_forge randomizer hedged q_s q h st :
  get_heap h shrincs_prf_st_loc = Some st ->
  get_heap h path_rom.ps_done_loc = true ->
  Pr_code (shrincs_prf_sign_body randomizer hedged q_s q) h = Pr_code fail h.
Proof.
move=> hs hd.
by rewrite /shrincs_prf_sign_body Pr_code_get hs Pr_code_get hd.
Qed.

Lemma shrincs_prf_gen_twice keys msgkey sp h st :
  get_heap h shrincs_prf_st_loc = Some st ->
  Pr_code (shrincs_prf_gen_body keys msgkey sp) h = Pr_code fail h.
Proof.
move=> hs.
rewrite /shrincs_prf_gen_body.
case: (shrincs_setup_valid sp) => //=.
by rewrite Pr_code_get hs.
Qed.

Lemma shrincs_prf_forge_no_key bit candidate h :
  get_heap h shrincs_prf_st_loc = None ->
  Pr_code (shrincs_prf_forge_body bit candidate) h = Pr_code fail h.
Proof.
move=> hs.
by rewrite /shrincs_prf_forge_body /shrincs_prf_check_body Pr_code_get hs
  /= Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.

Lemma shrincs_prf_forge_after_forge bit candidate h st :
  get_heap h shrincs_prf_st_loc = Some st ->
  get_heap h path_rom.ps_done_loc = true ->
  Pr_code (shrincs_prf_forge_body bit candidate) h = Pr_code fail h.
Proof.
move=> hs hd.
by rewrite /shrincs_prf_forge_body /shrincs_prf_check_body Pr_code_get hs
  Pr_code_get hd /= Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.

Lemma shrincs_prf_sign_invalid randomizer hedged q_s q h st :
  get_heap h shrincs_prf_st_loc = Some st ->
  get_heap h path_rom.ps_done_loc = false ->
  (get_heap h path_rom.ps_scnt_loc < q_s)%N ->
  ~~ fxmss_sf_message_valid q.1 ->
  Pr_code (shrincs_prf_sign_body randomizer hedged q_s q) h =
  Pr_code (ret None)
    (set_heap (set_heap h path_rom.ps_scnt_loc (get_heap h path_rom.ps_scnt_loc).+1)
      shrincs_prf_log_loc (q.1 :: get_heap h shrincs_prf_log_loc)).
Proof.
move=> hs hd hc hm.
by rewrite /shrincs_prf_sign_body Pr_code_get hs Pr_code_get hd Pr_code_get hc
  Pr_code_put Pr_code_get get_set_heap_neq // Pr_code_put (negbTE hm).
Qed.

From Shrincs.internal.ssprove.shrincs Require Import prf.reduction.

Lemma shrincs_keyed_terminal_abort_equiv hedged q_s q_h candidate answer :
  (_ ← resolve (shrincs_keyed_game hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (shrincs_keyed_game hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret (answer : bool)).
Proof.
rewrite /shrincs_keyed_game !shrincs_prf_resolve_forge /shrincs_prf_forge_body.
by rewrite !bind_assoc.
Qed.

Lemma shrincs_sampledkey_terminal_abort_equiv hedged q_s q_h candidate answer :
  (_ ← resolve (shrincs_sampledkey_game hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (shrincs_sampledkey_game hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret (answer : bool)).
Proof.
rewrite /shrincs_sampledkey_game !shrincs_prf_resolve_forge /shrincs_prf_forge_body.
by rewrite !bind_assoc.
Qed.

Lemma shrincs_R_prf_terminal_abort_equiv hedged q_s q_h candidate answer :
  (_ ← resolve (shrincs_R_prf_memo hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (shrincs_R_prf_memo hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret (answer : bool)).
Proof.
rewrite /shrincs_R_prf_memo !shrincs_prf_resolve_forge /shrincs_prf_forge_body.
by rewrite !bind_assoc.
Qed.

Lemma shrincs_R_prf_msg_terminal_abort_equiv hedged q_s q_h candidate answer :
  (_ ← resolve (shrincs_R_prf_msg_memo hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (shrincs_R_prf_msg_memo hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret (answer : bool)).
Proof.
rewrite /shrincs_R_prf_msg_memo !shrincs_prf_resolve_forge /shrincs_prf_forge_body.
by rewrite !bind_assoc.
Qed.

Lemma shrincs_keyed_gen_only hedged q_s q_h sp n answer :
  AdvOf (shrincs_keyed_game hedged q_s q_h)
    (guard_calls (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
by rewrite /shrincs_keyed_game !shrincs_prf_resolve_gen.
Qed.

Lemma shrincs_sampledkey_gen_only hedged q_s q_h sp n answer :
  AdvOf (shrincs_sampledkey_game hedged q_s q_h)
    (guard_calls (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
by rewrite /shrincs_sampledkey_game !shrincs_prf_resolve_gen.
Qed.

From Shrincs.internal.ssprove.shrincs Require Import prf.message_async.

Lemma shrincs_R_prf_msg_async_terminal_abort_equiv hedged q_s q_h candidate answer :
  (_ ← resolve (shrincs_R_prf_msg_async hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (shrincs_R_prf_msg_async hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret (answer : bool)).
Proof.
rewrite !shrincs_R_prf_msg_async_forge /shrincs_prf_forge_body.
by rewrite !bind_assoc.
Qed.
