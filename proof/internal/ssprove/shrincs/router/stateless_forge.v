(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateless_forge

    The intermediate verification invariant and the forwarded SLH terminal
    verdict, including the final flag update. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules chain.ud games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import games instance scheme shape model.wire
  prf.inputs prf.schedule bridge.model bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.model
  prf.inputs prf.message prf.substitution prf.sampling prf.schedule router.split router.stateless router.stateless_sim router.stateless_oracles router.stateless_sign router.stateless_tails router.stateless_sign_sim guard.path_rom.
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

Definition shrincs_stateless_check_inv q_s st log : precond :=
  shrincs_stateless_core_inv q_s 0 ⋊
  rem_inv lhs shrincs_prf_st_loc (Some st) ⋊
  rem_inv lhs shrincs_prf_log_loc log ⋊
  rem_inv lhs path_rom.ps_done_loc true ⋊
  rem_inv rhs slh_done_loc false.

Lemma r_shrincs_stateless_check_rom q_s st log x :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_check_inv q_s st log (s0,s1) ⦄
    path_rom.shared_lookup (shrincs_rom_scheme false) x ≈
    path_rom.shared_lookup (shrincs_rom_scheme false) x
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\
      shrincs_stateless_check_inv q_s st log (s0,s1) ⦄.
Proof.
apply: (r_reflexivity_alt (L := [fmap shrincs_prf_rom_loc])
  (shrincs_stateless_check_inv q_s st log)).
- rewrite /path_rom.shared_lookup. ssprove_valid.
- move=> l hl s0 s1 [[[[[[[[hi hs] hr] hlog] hc] hst] hlg] hd] hsd].
  apply: hi. by fmap_invert hl; fmap_solve.
- move=> l v hl.
  rewrite /shrincs_stateless_check_inv.
  apply: put_pre_cond_conj; last (apply: put_pre_cond_rem; by fmap_invert hl).
  apply: put_pre_cond_conj; last (apply: put_pre_cond_rem; by fmap_invert hl).
  apply: put_pre_cond_conj; last (apply: put_pre_cond_rem; by fmap_invert hl).
  apply: put_pre_cond_conj; last (apply: put_pre_cond_rem; by fmap_invert hl).
  apply: shrincs_stateless_core_inv_put. by fmap_invert hl.
Qed.

Lemma r_shrincs_stateless_terminal q_s st log cm signature md :
  (shrincs_stateless_route signature -> md = None) ->
  let verdict := fxmss_sf_message_valid cm &&
    shrincs_verify_finish st.2.2.1 cm signature md && (cm \notin log) in
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_check_inv q_s st log (s0,s1) ⦄
    ret (verdict && shrincs_stateless_route signature) ≈
    slh_forge_body true
      (shrincs_fxmss_rom_embed_message (slice st.2.2.1 32 16) cm,
       if verdict && shrincs_stateless_route signature then behead signature else [::])
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.
Proof.
move=> hmd verdict.
apply rpre_hypothesis_rule => s0 s1 [[[[hc hst] hlog] hd] hsd].
cbv beta iota delta [rem_inv get_side fst snd] in hst, hlog, hd, hsd.
have hs := proj2 (proj1 (proj1 (proj1 hc))).
cbv beta iota delta [rel_app get_side fst snd] in hs.
rewrite hst in hs.
case hlocal: (get_heap s1 shrincs_prf_st_loc) hs => [local|] hs;
  last by case: (get_heap s1 slh_state_loc) hs.
case hcomponent: (get_heap s1 slh_state_loc) hs => [[keys pk]|] hs;
  last contradiction.
case: hs => he hp hk hsf.
rewrite /slh_forge_body /slh_check_body.
cbn [bind].
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1);
  last by move=> t0 t1.
eapply (r_get_rhs_known slh_state_loc (Some (keys,pk))
  (fun '(t0,t1) => t0=s0 /\ t1=s1)); first by move=> t0 t1 [_ ->].
cbn [isSome getSome assertD bind fst snd].
eapply (r_get_rhs_known slh_done_loc false
  (fun '(t0,t1) => t0=s0 /\ t1=s1)); first by move=> t0 t1 [_ ->].
cbn [negb assertD bind].
eapply (r_get_rhs_known slh_log_loc (get_heap s1 slh_log_loc)
  (fun '(t0,t1) => t0=s0 /\ t1=s1)); first by move=> t0 t1 [_ ->].
have hsubset := proj2 (proj1 hc).
cbv beta iota delta [rel_app get_side fst snd] in hsubset.
rewrite hst hlog /shrincs_stateless_log_rel in hsubset.
match goal with |- ⊢ ⦃ ?pre ⦄ _ ≈ _ ⦃ _ ⦄ =>
  eapply (@r_put_rhs 'bool 'bool _ _ _ _ pre) end.
apply r_ret.
move=> t0 t1 [u1 [[-> ->] ->]].
split.
-
rewrite hp.
cbn [fst snd].
rewrite andTb.
symmetry.
exact: shrincs_stateless_terminal_verdict hsubset hmd.
-
case: hc => [[[[hi hs] hr] hl] hcount].
have hi' : heap_ignore shrincs_stateless_private (s0,set_heap s1 slh_done_loc true).
{
apply: heap_ignore_set_r;
  first by rewrite /shrincs_stateless_private !domm_set !in_fset1U /=.
exact hi.
}
cbv beta iota delta [shrincs_stateless_inv shrincs_stateless_core_inv
  rel_app get_side fst snd inv_conj].
cbv beta iota delta [rel_app get_side fst snd] in hs, hr, hl, hcount.
repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first reflexivity].
exact (conj (conj (conj (conj (conj hi' hs) hr) hl) hcount) hd).
Qed.
