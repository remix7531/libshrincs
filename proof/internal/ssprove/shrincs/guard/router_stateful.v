(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.guard.router_stateful

    The router checks setup, total signing and hash budgets and terminal
    finalization before forwarding component calls. These aborts hold for
    every package linked to its internal FXMSS interface. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical guard.common.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment router.stateful.
From mathcomp.experimental_reals Require Import distr.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_stateful_sign_no_key hedged q_s request G h :
  get_heap h shrincs_stateful_st_loc = None ->
  Pr_code (code_link (shrincs_stateful_sign_body hedged q_s request) G) h =
    Pr_code fail h.
Proof.
move=> hst.
rewrite /shrincs_stateful_sign_body.
cbn [code_link].
by rewrite Pr_code_get hst.
Qed.

Lemma shrincs_stateful_forge_no_key candidate G h :
  get_heap h shrincs_stateful_st_loc = None ->
  Pr_code (code_link (shrincs_stateful_forge_body candidate) G) h =
    Pr_code fail h.
Proof.
move=> hst.
rewrite /shrincs_stateful_forge_body /terminal_measure /shrincs_stateful_candidate.
cbn [code_link bind].
by rewrite Pr_code_get hst /= Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.

Lemma shrincs_stateful_sign_budget_abort hedged q_s request G h st :
  get_heap h shrincs_stateful_st_loc = Some st ->
  get_heap h shrincs_stateful_done_loc = false ->
  q_s <= get_heap h shrincs_stateful_scnt_loc ->
  Pr_code (code_link (shrincs_stateful_sign_body hedged q_s request) G) h =
    Pr_code fail h.
Proof.
move=> hst hd hq.
rewrite /shrincs_stateful_sign_body.
cbn [code_link].
by rewrite Pr_code_get hst Pr_code_get hd Pr_code_get ltnNge hq.
Qed.

Lemma shrincs_stateful_hash_budget_abort q_h x G h :
  get_heap h shrincs_stateful_done_loc = false ->
  q_h <= get_heap h shrincs_stateful_hcnt_loc ->
  Pr_code (code_link (shrincs_stateful_hash_body q_h x) G) h =
    Pr_code fail h.
Proof.
move=> hd hq.
rewrite /shrincs_stateful_hash_body.
cbn [code_link].
by rewrite Pr_code_get hd Pr_code_get ltnNge hq.
Qed.

Lemma shrincs_stateful_sign_after_forge hedged q_s request G h :
  get_heap h shrincs_stateful_done_loc = true ->
  Pr_code (code_link (shrincs_stateful_sign_body hedged q_s request) G) h =
    Pr_code fail h.
Proof.
move=> hd.
rewrite /shrincs_stateful_sign_body.
cbn [code_link].
rewrite Pr_code_get.
case: (get_heap h shrincs_stateful_st_loc) => [st|] //=.
by rewrite Pr_code_get hd.
Qed.

Lemma shrincs_stateful_hash_after_forge q_h x G h :
  get_heap h shrincs_stateful_done_loc = true ->
  Pr_code (code_link (shrincs_stateful_hash_body q_h x) G) h =
    Pr_code fail h.
Proof.
move=> hd.
rewrite /shrincs_stateful_hash_body.
cbn [code_link].
by rewrite Pr_code_get hd.
Qed.

Lemma shrincs_stateful_forge_after_forge candidate G h :
  get_heap h shrincs_stateful_done_loc = true ->
  Pr_code (code_link (shrincs_stateful_forge_body candidate) G) h =
    Pr_code fail h.
Proof.
move=> hd.
rewrite /shrincs_stateful_forge_body /terminal_measure /shrincs_stateful_candidate.
cbn [code_link bind].
rewrite Pr_code_get.
case: (get_heap h shrincs_stateful_st_loc) => [st|] /=;
  last by rewrite Pr_code_sample dlet_null_ext Pr_code_fail.
by rewrite Pr_code_get hd /= Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.

Lemma shrincs_stateful_gen_twice sp G h st :
  get_heap h shrincs_stateful_st_loc = Some st ->
  Pr_code (code_link (shrincs_stateful_gen_body sp) G) h = Pr_code fail h.
Proof.
move=> hs.
rewrite /shrincs_stateful_gen_body.
case: (shrincs_setup_valid sp).
- cbn [code_link].
  by rewrite Pr_code_get hs.
- reflexivity.
Qed.

Lemma shrincs_stateful_gen_after_forge sp G h :
  get_heap h shrincs_stateful_done_loc = true ->
  Pr_code (code_link (shrincs_stateful_gen_body sp) G) h = Pr_code fail h.
Proof.
move=> hd.
rewrite /shrincs_stateful_gen_body.
case: (shrincs_setup_valid sp).
- cbn [code_link].
  rewrite Pr_code_get.
  case: (get_heap h shrincs_stateful_st_loc) => [st|].
  + reflexivity.
  + cbn [code_link].
    by rewrite Pr_code_get hd.
- reflexivity.
Qed.

Lemma shrincs_stateful_sign_invalid hedged q_s request G h st :
  get_heap h shrincs_stateful_st_loc = Some st ->
  get_heap h shrincs_stateful_done_loc = false ->
  get_heap h shrincs_stateful_scnt_loc < q_s ->
  ~~ fxmss_sf_message_valid request.1 ->
  Pr_code (code_link (shrincs_stateful_sign_body hedged q_s request) G) h =
    Pr_code (ret None)
      (set_heap (set_heap h shrincs_stateful_scnt_loc
        (get_heap h shrincs_stateful_scnt_loc).+1)
        shrincs_stateful_log_loc (request.1 :: get_heap h shrincs_stateful_log_loc)).
Proof.
move=> hs hd hc hm.
rewrite /shrincs_stateful_sign_body.
cbn [code_link].
by rewrite Pr_code_get hs Pr_code_get hd Pr_code_get hc
  Pr_code_put Pr_code_get get_set_heap_neq // Pr_code_put (negbTE hm).
Qed.

Lemma shrincs_stateful_gen_invalid sp G h :
  ~~ shrincs_setup_valid sp ->
  Pr_code (code_link (shrincs_stateful_gen_body sp) G) h = Pr_code fail h.
Proof.
move=> hs.
by rewrite /shrincs_stateful_gen_body (negbTE hs).
Qed.

Lemma shrincs_stateful_gen_invalid_guard hedged q_s q_h sp G h :
  ~~ shrincs_setup_valid sp ->
  Pr_code (code_link
    (resolve (shrincs_R_stateful hedged q_s q_h)
      (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp) G) h = Pr_code fail h.
Proof.
rewrite /shrincs_R_stateful /resolve /= coerce_kleisliE.
exact: shrincs_stateful_gen_invalid.
Qed.
