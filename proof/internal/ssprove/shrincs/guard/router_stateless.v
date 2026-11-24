(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.guard.router_stateless

    Setup, all-attempt budgets and finalization are checked locally before
    the stateless router forwards any component operation. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical guard.common.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment router.stateless.
From Shrincs.internal.ssprove.slh Require Import games.
From mathcomp.experimental_reals Require Import distr.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_stateless_gen_invalid_guard hedged q_s q_h sp G h :
  ~~ shrincs_setup_valid sp ->
  Pr_code (code_link
    (resolve (shrincs_R_stateless hedged q_s q_h)
      (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp) G) h = Pr_code fail h.
Proof.
move=> hs.
by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE
  /shrincs_stateless_gen_body (negbTE hs).
Qed.

Lemma shrincs_stateless_gen_twice sp G h st :
  get_heap h shrincs_prf_st_loc = Some st ->
  Pr_code (code_link (shrincs_stateless_gen_body sp) G) h = Pr_code fail h.
Proof.
move=> hs.
rewrite /shrincs_stateless_gen_body.
case: shrincs_setup_valid; last reflexivity.
cbn [code_link].
by rewrite Pr_code_get hs.
Qed.

Lemma shrincs_stateless_sign_no_key hedged q_s request G h :
  get_heap h shrincs_prf_st_loc = None ->
  Pr_code (code_link (shrincs_stateless_sign_body hedged q_s request) G) h =
    Pr_code fail h.
Proof.
move=> hs.
case: request => cm path.
case: path; rewrite /shrincs_stateless_sign_body /shrincs_prf_sign_body;
  cbn [code_link fst snd]; by rewrite Pr_code_get hs.
Qed.

Lemma shrincs_stateless_sign_budget_abort hedged q_s request G h st :
  get_heap h shrincs_prf_st_loc = Some st ->
  get_heap h path_rom.ps_done_loc = false ->
  q_s <= get_heap h path_rom.ps_scnt_loc ->
  Pr_code (code_link (shrincs_stateless_sign_body hedged q_s request) G) h =
    Pr_code fail h.
Proof.
move=> hs hd hq.
case: request => cm path.
case: path; rewrite /shrincs_stateless_sign_body /shrincs_prf_sign_body;
  cbn [code_link fst snd];
  by rewrite Pr_code_get hs Pr_code_get hd Pr_code_get ltnNge hq.
Qed.

Lemma shrincs_stateless_sign_after_forge hedged q_s request G h :
  get_heap h path_rom.ps_done_loc = true ->
  Pr_code (code_link (shrincs_stateless_sign_body hedged q_s request) G) h =
    Pr_code fail h.
Proof.
move=> hd.
case: request => cm path.
case: path; rewrite /shrincs_stateless_sign_body /shrincs_prf_sign_body;
  cbn [code_link fst snd]; rewrite Pr_code_get;
  case: (get_heap h shrincs_prf_st_loc) => [st|] //=;
  by rewrite Pr_code_get hd.
Qed.

Lemma shrincs_stateless_forge_no_key candidate G h :
  get_heap h shrincs_prf_st_loc = None ->
  Pr_code (code_link (shrincs_stateless_check_body candidate) G) h =
    Pr_code fail h.
Proof.
move=> hs.
rewrite /shrincs_stateless_check_body /slh_measure /shrincs_stateless_candidate_body.
cbn [code_link bind].
by rewrite Pr_code_get hs /= Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.

Lemma shrincs_stateless_forge_after_forge candidate G h :
  get_heap h path_rom.ps_done_loc = true ->
  Pr_code (code_link (shrincs_stateless_check_body candidate) G) h =
    Pr_code fail h.
Proof.
move=> hd.
rewrite /shrincs_stateless_check_body /slh_measure /shrincs_stateless_candidate_body
  /shrincs_prf_check_body.
cbn [code_link bind].
rewrite Pr_code_get.
case hs: (get_heap h shrincs_prf_st_loc) => [st|] /=;
  last by rewrite Pr_code_sample dlet_null_ext Pr_code_fail.
by rewrite Pr_code_get hs Pr_code_get hd /= Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.

Lemma shrincs_stateless_hash_budget_abort hedged q_s q_h x G h :
  get_heap h path_rom.ps_done_loc = false ->
  q_h <= get_heap h path_rom.ps_hcnt_loc ->
  Pr_code (code_link
    (resolve (shrincs_R_stateless hedged q_s q_h)
      (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) x) G) h =
    Pr_code fail h.
Proof.
move=> hd hq.
rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE /path_rom.hash_body.
cbn [code_link].
by rewrite Pr_code_get hd Pr_code_get ltnNge hq.
Qed.
