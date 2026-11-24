(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateless_sign

    Signing simulation for both routes, with shared attempt charging,
    leaf consumption, and tagged randomizer tables. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules chain.ud games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import games instance scheme model.wire
  prf.inputs prf.schedule bridge.model bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.model
  prf.inputs prf.substitution prf.sampling prf.schedule router.split router.stateless router.stateless_sim router.stateless_oracles.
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

Definition shrincs_stateless_advance (st : shrincs_prf_state) : shrincs_prf_state :=
  (st.1, (st.2.1, (st.2.2.1, (st.2.2.2.1, st.2.2.2.2.+1)))).

Lemma shrincs_stateless_state_advance st0 st1 component :
  shrincs_stateless_state_rel (Some st0) (Some st1) component ->
  shrincs_stateless_state_rel (Some (shrincs_stateless_advance st0))
    (Some (shrincs_stateless_advance st1)) component.
Proof.
case: component => [[keys pk]|]; last by rewrite /shrincs_stateless_state_rel.
cbv beta iota delta [shrincs_stateless_state_rel shrincs_stateless_advance fst snd].
move=> [he hp hk hsf].
split.
- exact (congr1 (fun t : bytes 48 × (shrincs_setup × 'nat) =>
    (t.1, (t.2.1,t.2.2.+1))) he).
- exact hp.
- exact hk.
- exact hsf.
Qed.

Lemma shrincs_stateless_inv_advance q_s slack s0 s1 st0 st1 :
  shrincs_stateless_inv q_s slack (s0,s1) ->
  get_heap s0 shrincs_prf_st_loc = Some st0 ->
  get_heap s1 shrincs_prf_st_loc = Some st1 ->
  shrincs_stateless_inv q_s slack
    (set_heap s0 shrincs_prf_st_loc (Some (shrincs_stateless_advance st0)),
     set_heap s1 shrincs_prf_st_loc (Some (shrincs_stateless_advance st1))).
Proof.
move=> [[[[[hi hs] hr] hl] hc] hd] h0 h1.
cbv beta iota delta [rel_app get_side fst snd] in hs, hr, hl, hc, hd.
rewrite h0 h1 in hs.
rewrite h0 in hl.
have hs' := @shrincs_stateless_state_advance st0 st1 _ hs.
have hi' : heap_ignore shrincs_stateless_private
    (set_heap s0 shrincs_prf_st_loc (Some (shrincs_stateless_advance st0)),
     set_heap s1 shrincs_prf_st_loc (Some (shrincs_stateless_advance st1))).
{
apply: heap_ignore_set_l;
    first by rewrite /shrincs_stateless_private !domm_set !in_fset1U /=.
apply: heap_ignore_set_r;
    first by rewrite /shrincs_stateless_private !domm_set !in_fset1U /=.
exact hi.
}
cbv beta iota delta [shrincs_stateless_inv shrincs_stateless_core_inv
  rel_app get_side fst snd inv_conj].
repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first reflexivity].
exact (conj (conj (conj (conj (conj hi' hs') hr) hl) hc) hd).
Qed.

Lemma r_shrincs_stateless_rom q_s slack x :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s slack (s0,s1) ⦄
    path_rom.shared_lookup (shrincs_rom_scheme false) x ≈
    path_rom.shared_lookup (shrincs_rom_scheme false) x
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s slack (s0,s1) ⦄.
Proof.
apply: (r_reflexivity_alt (L := [fmap shrincs_prf_rom_loc])
  (shrincs_stateless_inv q_s slack)).
- rewrite /path_rom.shared_lookup.
  ssprove_valid.
- move=> l hl s0 s1 [[[[[hi hs] hr] hlog] hc] hd].
  apply: hi.
  by fmap_invert hl; fmap_solve.
- move=> l v hl.
  apply: shrincs_stateless_inv_put_public.
  by fmap_invert hl.
Qed.

Definition shrincs_stateless_sign_prefix (q_s : nat) (cm : shrincs_message) :
    raw_code shrincs_prf_state :=
  st ← getSome shrincs_prf_st_loc ;;
  done ← get path_rom.ps_done_loc ;;
  #assert ~~ done ;;
  count ← get path_rom.ps_scnt_loc ;;
  #assert count < q_s ;;
  #put path_rom.ps_scnt_loc := count.+1 ;;
  log ← get shrincs_prf_log_loc ;;
  #put shrincs_prf_log_loc := cm :: log ;;
  ret st.

Definition shrincs_stateless_sign_ready q_s cm st0 st1 : precond :=
  fun '(s0,s1) =>
    shrincs_stateless_inv q_s 1 (s0,s1) /\
    get_heap s0 shrincs_prf_st_loc = Some st0 /\
    get_heap s1 shrincs_prf_st_loc = Some st1 /\
    get_heap s0 path_rom.ps_done_loc = false /\
    cm \in get_heap s0 shrincs_prf_log_loc.

Lemma r_shrincs_stateless_sign_prefix q_s cm :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) ⦄
    shrincs_stateless_sign_prefix q_s cm ≈ shrincs_stateless_sign_prefix q_s cm
    ⦃ fun '(st0,s0) '(st1,s1) => shrincs_stateless_sign_ready q_s cm st0 st1 (s0,s1) ⦄.
Proof.
rewrite /shrincs_stateless_sign_prefix.
eapply r_get_remember_lhs => st0.
eapply r_get_remember_rhs => st1.
eapply (r_fact (isSome st0 = isSome st1)).
{
move=> s0 s1 [[[[[[[hi hs] hr] hl] hc] hd] h0] h1].
have he := proj1 (shrincs_stateless_state_initialized _ _ _ hs).
rewrite /rem_inv /get_side /= in h0 h1.
by rewrite -h0 -h1.
}
move=> he.
case: st0 st1 he => [st0|] [st1|] he; try discriminate.
-
cbn [getSome bind].
eapply r_get_vs_get_remember_lhs => done.
apply: r_assertD_same => hdone.
case: done hdone => [|] hdone; first discriminate.
eapply r_get_vs_get_remember_lhs => count.
apply: r_assertD_same => hcount.
apply r_put_lhs.
apply r_put_rhs.
eapply r_get_vs_get_remember_lhs => log.
apply r_put_lhs.
apply r_put_rhs.
apply r_ret.
move=> s0 s1 h.
case: h => u1 [h ->].
case: h => u0 [[h hlog] ->].
case: h => v1 [h ->].
case: h => v0 [[[[[hi hst0] hst1] hdone0] hcount0] hu0].
subst u0.
cbv beta iota delta [rem_inv get_side fst snd] in hst0, hst1, hdone0, hcount0, hlog.
rewrite get_set_heap_neq in hlog; first reflexivity.
have hcharge := @shrincs_stateless_inv_charge q_s count v0 v1 hi hcount0 hcount.
have hsome : isSome (get_heap (set_heap v0 path_rom.ps_scnt_loc count.+1) shrincs_prf_st_loc).
{
rewrite get_set_heap_neq; first reflexivity.
by rewrite hst0.
}
have hlogged := @shrincs_stateless_inv_log q_s 1
  (set_heap v0 path_rom.ps_scnt_loc count.+1)
  (set_heap v1 path_rom.ps_scnt_loc count.+1) cm hcharge hsome.
rewrite (get_set_heap_neq _ path_rom.ps_scnt_loc _ shrincs_prf_log_loc) in hlogged;
  first reflexivity.
rewrite hlog in hlogged.
rewrite /shrincs_stateless_sign_ready.
split; first exact hlogged.
repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first reflexivity].
repeat split; try assumption.
by rewrite in_cons eqxx.
-
exact: r_fail.
Unshelve.
move=> [s0 s1] [u1 [h ->]].
case: h => u0 [h ->].
case: h => [[[[hi h0] h1] hdone0] hcount0].
case: hi => [[[[[hi hs] hr] hl] hc] hd].
cbv beta iota delta [rel_app get_side fst snd].
repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first reflexivity].
exact: hi shrincs_prf_log_loc (ltac:(fmap_solve)).
Qed.
