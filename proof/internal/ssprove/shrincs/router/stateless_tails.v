(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateless_tails

    Signing tails and their coupling through the stateless router. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules chain.ud games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import games instance scheme shape model.wire
  prf.inputs prf.schedule bridge.model bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.model
  prf.inputs prf.message prf.substitution prf.sampling prf.schedule router.split router.stateless router.stateless_sim router.stateless_oracles router.stateless_sign.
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

Definition shrincs_stateless_sf_tail (st : shrincs_prf_state)
    (cm : shrincs_message) : raw_code ('option shrincs_signature) :=
  let pp := slice st.2.2.1 0 16 in
  let sl_root := slice st.2.2.1 16 16 in
  let sf_root := slice st.2.2.1 32 16 in
  let sp := st.2.2.2.1 in
  match shrincs_fxmss_select_leaf sp.1 sp.2 st.2.2.2.2 with
  | None => ret None
  | Some a =>
      #put shrincs_prf_st_loc := Some (shrincs_stateless_advance st) ;;
      let payload := shrincs_sf_bound_message cm.2 cm.1 sl_root in
      r ← shrincs_prf_randomizer (shrincs_fxmss_prf_msg_input pp a payload) ;;
      md ← path_rom.shared_lookup (shrincs_rom_scheme false)
        (r, ((pp, sf_root),
          ((Z.to_nat (wunsigned a.1), Z.to_nat (wunsigned a.2)), payload))) ;;
      ret (shrincs_prf_stateful_signature pp sp.1 sp.2 st.1 a r md)
  end.

Definition shrincs_stateless_full_tail hedged (request : shrincs_message × 'bool)
    (st : shrincs_prf_state) : raw_code ('option shrincs_signature) :=
  if fxmss_sf_message_valid request.1 then
    if request.2 then
      random ← shrincs_prf_msg_randomness hedged (slice st.2.2.1 0 16) ;;
      r ← shrincs_prf_randomizer (shrincs_slh_prf_msg_input random
        (shrincs_sf_bound_message request.1.2 request.1.1 (slice st.2.2.1 32 16))) ;;
      ret (Some (shrincs_prf_stateless_signature (slice st.2.2.1 0 16)
        (slice st.2.2.1 16 16) (slice st.2.2.1 32 16) st.1 r request.1))
    else shrincs_stateless_sf_tail st request.1
  else ret None.

Lemma r_shrincs_stateless_sf_tail q_s cm st0 st1 :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) /\
      get_heap s0 shrincs_prf_st_loc = Some st0 /\
      get_heap s1 shrincs_prf_st_loc = Some st1 ⦄
    shrincs_stateless_sf_tail st0 cm ≈ shrincs_stateless_sf_tail st1 cm
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.
Proof.
eapply (@r_fact ('option shrincs_signature) ('option shrincs_signature)
  (st0.2.2 = st1.2.2 /\
    shrincs_prf_stateful_keys (slice st0.2.2.1 0 16)
      st0.2.2.2.1.1 (uint U8 st0.2.2.2.1.2) st0.1 =
    shrincs_prf_stateful_keys (slice st0.2.2.1 0 16)
      st0.2.2.2.1.1 (uint U8 st0.2.2.2.1.2) st1.1)
  (fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) /\
    get_heap s0 shrincs_prf_st_loc = Some st0 /\
    get_heap s1 shrincs_prf_st_loc = Some st1)).
{
move=> s0 s1 [[[[[[hi hs] hr] hl] hc] hd] [h0 h1]].
cbv beta iota delta [rel_app get_side fst snd] in hs.
rewrite h0 h1 in hs.
case: (get_heap s1 slh_state_loc) hs => [[keys pk]|] hs; last contradiction.
case: hs => he hp hk hsf.
exact (conj he hsf).
}
move=> [he hk].
case: st0 st1 he hk => tab0 [kp0 [pk0 [sp0 n0]]] [tab1 [kp1 [pk1 [sp1 n1]]]].
cbn [fst snd].
move=> [= <- <- <-] hk.
rewrite /shrincs_stateless_sf_tail.
cbn [fst snd].
case: shrincs_fxmss_select_leaf => [a|].
-
match goal with |- ⊢ ⦃ ?pre ⦄ _ ≈ _ ⦃ _ ⦄ =>
  eapply (@r_put_lhs ('option shrincs_signature) ('option shrincs_signature)
    _ _ _ _ pre) end.
apply r_put_rhs.
eapply rpre_weaken_rule with
  (pre := fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1)).
2: {
move=> s0 s1 [u1 [h ->]].
case: h => u0 [[hi [h0 h1]] ->].
exact: shrincs_stateless_inv_advance hi h0 h1.
}
rewrite /shrincs_fxmss_prf_msg_input.
eapply r_bind; first exact: r_shrincs_stateless_randomizer_sf.
move=> r0 r1.
eapply rpre_hypothesis_rule => s0 s1 [-> hi].
eapply rpre_weaken_rule.
2: { move=> t0 t1 [/= -> ->]. exact hi. }
eapply rpre_weaken_rule with
  (pre := fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1)); last by [].
eapply r_bind; first exact: r_shrincs_stateless_rom.
move=> md0 md1.
apply r_ret.
move=> t0 t1 [-> hinv].
split; last exact hinv.
by rewrite /shrincs_prf_stateful_signature hk.
-
apply r_ret.
by move=> s0 s1 [hi _]; split.
Qed.

Lemma r_shrincs_stateless_sl_tail hedged q_s cm st0 st1 :
  fxmss_sf_message_valid cm ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_sign_ready q_s cm st0 st1 (s0,s1) ⦄
    shrincs_stateless_full_tail hedged (cm,true) st0 ≈
    (signature ← slh_sign_body hedged q_s
       (shrincs_fxmss_rom_embed_message (slice st1.2.2.1 32 16) cm) ;;
     ret (omap (fun signature => uint U8 FXMSS_HEIGHT :: signature) signature))
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.
Proof.
move=> hvalid.
apply rpre_hypothesis_rule => s0 s1 hready.
case: hready => hi [h0 [h1 [hdone hlog]]].
have hs := proj2 (proj1 (proj1 (proj1 (proj1 hi)))).
cbv beta iota delta [rel_app get_side fst snd] in hs.
rewrite h0 h1 in hs.
case hcomponent: (get_heap s1 slh_state_loc) hs => [[keys pk]|] hs; last contradiction.
case: hs => he hp hk hsf.
rewrite /shrincs_stateless_full_tail /= hvalid.
rewrite -he /slh_sign_body.
cbn [bind].
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1); last by move=> t0 t1.
eapply (r_get_rhs_known slh_state_loc (Some (keys,pk)) (fun '(t0,t1) => t0 = s0 /\ t1 = s1)).
{
by move=> t0 t1 [_ ->].
}
cbn [isSome getSome assertD bind fst snd].
eapply (r_get_rhs_known slh_done_loc false (fun '(t0,t1) => t0 = s0 /\ t1 = s1)).
{
move=> t0 t1 [_ ->].
have hd := proj2 hi.
cbv beta iota delta [rel_app get_side fst snd] in hd.
exact: eq_trans (esym hd) hdone.
}
cbn [negb assertD bind].
eapply (r_get_rhs_known slh_count_loc (get_heap s1 slh_count_loc) (fun '(t0,t1) => t0 = s0 /\ t1 = s1)); first by move=> t0 t1 [_ ->].
have hcap : get_heap s1 slh_count_loc < q_s.
{
have hc := proj2 (proj1 hi).
cbv beta iota delta [rel_app get_side fst snd] in hc.
rewrite -addn1.
exact: leq_trans (proj1 hc) (proj2 hc).
}
rewrite hcap.
cbn [assertD bind].
match goal with |- ⊢ ⦃ ?pre ⦄ _ ≈ _ ⦃ _ ⦄ => eapply (@r_put_rhs ('option shrincs_signature) ('option shrincs_signature) _ _ _ _ pre) end.
eapply (r_get_rhs_known slh_log_loc (get_heap s1 slh_log_loc)).
{
move=> t0 t1 [u1 [[_ ->] ->]].
rewrite get_set_heap_neq; first reflexivity.
reflexivity.
}
apply r_put_rhs.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => shrincs_stateless_inv q_s 0 (t0,t1)).
2: {
move=> t0 t1 [v1 [h ->]].
case: h => u1 [[-> ->] ->].
exact: shrincs_stateless_inv_forward hi h0 hlog.
}
rewrite (@shrincs_stateless_message_valid (slice st0.2.2.1 32 16) cm hvalid) hp hk.
cbn [fst snd].
rewrite /shrincs_slh_prf_msg_input shrincs_stateless_frame.
rewrite !bind_assoc.
eapply r_scheme_bind with (c := shrincs_prf_msg_randomness hedged (slice st0.2.2.1 0 16)); first exact: prog_valid.
move=> random.
change (⊢ ⦃ fun '(t0,t1) => shrincs_stateless_inv q_s 0 (t0,t1) ⦄
 (r ← shrincs_prf_randomizer (false, random ++ shrincs_sf_bound_message cm.2 cm.1 (slice st0.2.2.1 32 16)) ;;
 ret (Some (shrincs_prf_stateless_signature (slice st0.2.2.1 0 16) (slice st0.2.2.1 16 16) (slice st0.2.2.1 32 16) st0.1 r cm))) ≈
 (signature ← (r ← slh_randomizer (false, random ++ shrincs_sf_bound_message cm.2 cm.1 (slice st0.2.2.1 32 16)) ;;
 ret (Some (slh_model_sign (shrincs_prf_stateless_keys (slice st0.2.2.1 0 16) st0.1) (slice st0.2.2.1 0 16, slice st0.2.2.1 16 16) (shrincs_fxmss_rom_embed_message (slice st0.2.2.1 32 16) cm) r))) ;;
 ret (omap (fun signature => uint U8 FXMSS_HEIGHT :: signature) signature))
 ⦃ fun '(v0,t0) '(v1,t1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (t0,t1) ⦄).
 rewrite bind_assoc.
 eapply r_bind; first exact: r_shrincs_stateless_randomizer_sl.
 move=> r0 r1. cbn [bind omap]. apply r_ret.
 move=> t0 t1 [-> hinv]. split; last exact hinv.
 by rewrite shrincs_stateless_signature.
 Qed.

Lemma shrincs_stateless_sign_factor hedged q_s request :
  ⊢ ⦃ fun '(s0,s1) => s0=s1 ⦄
    shrincs_prf_sign_body (fun _ => shrincs_prf_randomizer) hedged q_s request ≈
    (st ← shrincs_stateless_sign_prefix q_s request.1 ;;
     shrincs_stateless_full_tail hedged request st) ⦃ eq ⦄.
Proof.
rewrite /shrincs_prf_sign_body /shrincs_stateless_sign_prefix.
cbn [bind].
ssprove_sync_eq.
move=> st.
eapply r_transR; first exact: r_bind_assertD_sym.
ssprove_sync_eq.
move=> hs.
cbn [bind].
ssprove_sync_eq.
move=> done.
eapply r_transR; first exact: r_bind_assertD_sym.
ssprove_sync_eq.
move=> hd.
cbn [bind].
ssprove_sync_eq.
move=> count.
eapply r_transR; first exact: r_bind_assertD_sym.
ssprove_sync_eq.
move=> hc.
cbn [bind].
ssprove_sync_eq.
ssprove_sync_eq.
move=> log.
cbn [bind].
ssprove_sync_eq.
cbn [bind].
case: (getSome st hs) => table [kp [pk [sp next]]].
apply rreflexivity_rule.
Qed.
