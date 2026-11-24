(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateless_forge_sim

    The complete terminal-oracle simulation, preserving shared ROM effects
    before the stateless route is forwarded to SLH CHECK. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules chain.ud games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import games instance scheme shape model.wire
  prf.inputs prf.schedule bridge.model bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.model
  prf.inputs prf.message prf.substitution prf.sampling prf.schedule router.split router.stateless router.stateless_sim router.stateless_oracles router.stateless_sign router.stateless_tails router.stateless_sign_sim router.stateless_forge guard.path_rom.
From Shrincs.internal.ssprove.slh Require Import games params model.address
  bridge.table.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt Lia.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_stateless_check_begin q_s s0 s1 st log :
  shrincs_stateless_inv q_s 0 (s0,s1) ->
  get_heap s0 shrincs_prf_st_loc = Some st ->
  get_heap s0 shrincs_prf_log_loc = log ->
  get_heap s0 path_rom.ps_done_loc = false ->
  shrincs_stateless_check_inv q_s st log
    (set_heap s0 path_rom.ps_done_loc true,
     set_heap s1 path_rom.ps_done_loc true).
Proof.
move=> [hc hd] hst hlog hdone.
have hc' := @shrincs_stateless_core_inv_put q_s 0 path_rom.ps_done_loc true
  (ltac:(reflexivity)) s0 s1 hc.
cbv beta iota delta [rel_app get_side fst snd] in hd.
rewrite /shrincs_stateless_check_inv /inv_conj.
cbv beta iota delta [rem_inv get_side fst snd].
repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first reflexivity].
exact (conj (conj (conj (conj hc' hst) hlog) erefl)
  (eq_trans (esym hd) hdone)).
Qed.

Lemma r_shrincs_stateless_forge hedged q_s candidate :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) ⦄
    shrincs_route_forge_body true true candidate ≈
    code_link (shrincs_stateless_check_body candidate)
      (slh_ideal_eucma_game hedged q_s true)
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.
Proof.
apply rpre_hypothesis_rule => s0 s1 hi.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1);
  last by move=> t0 t1.
have hs := proj2 (proj1 (proj1 (proj1 (proj1 hi)))).
cbv beta iota delta [rel_app get_side fst snd] in hs.
have heq := proj1 (shrincs_stateless_state_initialized _ _ _ hs).
rewrite /shrincs_route_forge_body /shrincs_stateless_check_body /slh_measure
  /shrincs_stateless_candidate_body /shrincs_prf_check_body.
cbn [code_link bind].
eapply r_get_remember_lhs with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1) => full.
eapply (r_fact (full = get_heap s0 shrincs_prf_st_loc)).
{ move=> t0 t1 [[-> _] hf]. exact: esym hf. }
move=> ->.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1);
  last by move=> t0 t1 [h _].
eapply (r_get_rhs_known shrincs_prf_st_loc (get_heap s1 shrincs_prf_st_loc)
  (fun '(t0,t1) => t0=s0 /\ t1=s1)); first by move=> t0 t1 [_ ->].
case h0: (get_heap s0 shrincs_prf_st_loc) heq hs => [st0|];
  case h1: (get_heap s1 shrincs_prf_st_loc) => [st1|] heq hs; try discriminate.
-
cbn [isSome getSome assertD bind code_link].
eapply (r_get_rhs_known shrincs_prf_st_loc (Some st1)
  (fun '(t0,t1) => t0=s0 /\ t1=s1)); first by move=> t0 t1 [_ ->].
cbn [isSome getSome assertD bind code_link].
eapply r_get_remember_lhs with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1) => done.
eapply (r_fact (done = get_heap s0 path_rom.ps_done_loc)).
{ move=> t0 t1 [[-> _] hf]. exact: esym hf. }
move=> ->.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1);
  last by move=> t0 t1 [h _].
eapply (r_get_rhs_known path_rom.ps_done_loc (get_heap s0 path_rom.ps_done_loc)
  (fun '(t0,t1) => t0=s0 /\ t1=s1)).
{
move=> t0 t1 [_ ->].
symmetry.
apply: (proj1 (proj1 (proj1 (proj1 (proj1 hi))))).
fmap_solve.
}
case hdone: (get_heap s0 path_rom.ps_done_loc).
+
cbn [negb assertD bind code_link].
eapply r_transL; first exact: r_fail_bind_rhs.
rewrite !code_link_bind.
rewrite (code_link_scheme emptym _ _ _ (valid_fail _ _ _)).
rewrite bind_assoc.
exact: r_fail_bind_rhs.
+
case: (get_heap s1 slh_state_loc) hs => [[keys pk]|] hs; last contradiction.
case: hs => he hp hk hsf.
rewrite -he.
cbn [negb assertD bind code_link].
match goal with |- ⊢ ⦃ ?pre ⦄ _ ≈ _ ⦃ _ ⦄ =>
  eapply (@r_put_lhs 'bool 'bool _ _ _ _ pre) end.
apply r_put_rhs.
eapply r_get_remember_lhs => log.
eapply (r_fact (log = get_heap s0 shrincs_prf_log_loc)).
{
move=> t0 t1 [[u1 [h ->]] hlog].
case: h => u0 [[hu _] ht].
subst u0 t0.
cbv beta iota delta [rem_inv get_side fst snd] in hlog.
rewrite get_set_heap_neq in hlog; first reflexivity.
exact: esym hlog.
}
move=> ->.
eapply (r_get_rhs_known shrincs_prf_log_loc (get_heap s0 shrincs_prf_log_loc)).
{
move=> t0 t1 [[u1 [h ->]] _].
case: h => u0 [[_ ->] _].
rewrite get_set_heap_neq; first reflexivity.
symmetry.
apply: (proj1 (proj1 (proj1 (proj1 (proj1 hi))))).
fmap_solve.
}
eapply rpre_weaken_rule with (pre := fun '(t0,t1) =>
  shrincs_stateless_check_inv q_s st0 (get_heap s0 shrincs_prf_log_loc) (t0,t1)).
2: {
move=> t0 t1 [[u1 [h ->]] _].
case: h => u0 [[hu0 hu1] ht0].
subst u0 u1 t0.
exact: shrincs_stateless_check_begin hi h0 erefl hdone.
}
case hv: (fxmss_sf_message_valid candidate.1).
*
rewrite !code_link_bind.
rewrite (code_link_scheme [fmap shrincs_prf_rom_loc] _ _ _
  (ltac:(rewrite /path_rom.optional_lookup /path_rom.shared_lookup; ssprove_valid))).
{ rewrite /path_rom.optional_lookup /path_rom.shared_lookup. ssprove_valid. }
rewrite !bind_assoc.
cbn [code_link bind].
rewrite /slh_ideal_eucma_game /resolve /= coerce_kleisliE.
case hq: (fxmss_sf_verify_query st0.2.2.1 candidate.1 candidate.2) => [x|].
--
rewrite /path_rom.optional_lookup !bind_assoc.
eapply r_bind; first exact: r_shrincs_stateless_check_rom.
move=> md0 md1.
cbn [bind].
apply rpre_hypothesis_rule => t0 t1 [-> hinv].
eapply rpre_weaken_rule with (pre := fun '(u0,u1) =>
  shrincs_stateless_check_inv q_s st0 (get_heap s0 shrincs_prf_log_loc) (u0,u1)).
2: by move=> u0 u1 [/= -> ->].
rewrite eqb_id bind_ret.
have hmd : shrincs_stateless_route candidate.2 -> Some md1 = None.
{
move=> hr.
case: candidate.2 hq hr => [|indicator rest] hq hr; first discriminate.
move/eqP: hr => hi'.
subst indicator.
rewrite shrincs_stateless_verify_query in hq.
discriminate.
}
have ht := @r_shrincs_stateless_terminal q_s st0 (get_heap s0 shrincs_prf_log_loc)
  candidate.1 candidate.2 (Some md1) hmd.
rewrite hv andTb in ht.
exact ht.
--
rewrite /path_rom.optional_lookup.
cbn [bind].
rewrite eqb_id bind_ret.
have ht := @r_shrincs_stateless_terminal q_s st0 (get_heap s0 shrincs_prf_log_loc)
  candidate.1 candidate.2 None (fun _ => erefl).
rewrite hv andTb in ht.
exact ht.
*
cbn [bind code_link andb].
rewrite /slh_ideal_eucma_game /resolve /= coerce_kleisliE bind_ret.
have ht := @r_shrincs_stateless_terminal q_s st0 (get_heap s0 shrincs_prf_log_loc)
  candidate.1 candidate.2 None (fun _ => erefl).
rewrite hv !andFb in ht.
exact ht.
-
cbn [isSome getSome assertD bind code_link].
eapply r_transL; first exact: r_fail_bind_rhs.
rewrite !code_link_bind.
rewrite (code_link_scheme emptym _ _ _ (valid_fail _ _ _)).
exact: r_fail_bind_rhs.
Qed.
