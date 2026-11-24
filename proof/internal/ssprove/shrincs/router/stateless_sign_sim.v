(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateless_sign_sim

    The complete signing-oracle simulation, including attempt charging,
    domain refusals and both signing routes. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules chain.ud games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import games instance scheme shape model.wire
  prf.inputs prf.schedule bridge.model bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.model
  prf.inputs prf.message prf.substitution prf.sampling prf.schedule router.split router.stateless router.stateless_sim router.stateless_oracles router.stateless_sign router.stateless_tails.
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

Definition shrincs_stateless_local_tail hedged q_s
    (request : shrincs_message × 'bool) (st : shrincs_prf_state) :
    raw_code ('option shrincs_signature) :=
  if fxmss_sf_message_valid request.1 then
    if request.2 then
      signature ← slh_sign_body hedged q_s
        (shrincs_fxmss_rom_embed_message (slice st.2.2.1 32 16) request.1) ;;
      ret (omap (fun signature => uint U8 FXMSS_HEIGHT :: signature) signature)
    else shrincs_stateless_sf_tail st request.1
  else ret None.

Lemma shrincs_stateless_local_factor hedged q_s request :
  ⊢ ⦃ fun '(s0,s1) => s0=s1 ⦄
    code_link (shrincs_stateless_sign_body hedged q_s request)
      (slh_ideal_eucma_game hedged q_s true) ≈
    (st ← shrincs_stateless_sign_prefix q_s request.1 ;;
     shrincs_stateless_local_tail hedged q_s request st) ⦃ eq ⦄.
Proof.
case: request => cm path.
case: path.
-
rewrite /shrincs_stateless_sign_body /shrincs_stateless_sign_prefix.
cbn [fst snd code_link bind].
ssprove_sync_eq.
move=> st.
eapply r_transR; first exact: r_bind_assertD_sym.
rewrite code_link_assertD.
ssprove_sync_eq.
move=> hs.
cbn [bind code_link].
ssprove_sync_eq.
move=> done.
eapply r_transR; first exact: r_bind_assertD_sym.
rewrite code_link_assertD.
ssprove_sync_eq.
move=> hd.
cbn [bind code_link].
ssprove_sync_eq.
move=> count.
eapply r_transR; first exact: r_bind_assertD_sym.
rewrite code_link_assertD.
ssprove_sync_eq.
move=> hc.
cbn [bind code_link].
ssprove_sync_eq.
ssprove_sync_eq.
move=> log.
cbn [bind code_link].
ssprove_sync_eq.
cbn [bind code_link].
rewrite /shrincs_stateless_local_tail.
cbn [fst snd].
case: fxmss_sf_message_valid; last exact: rreflexivity_rule.
cbn [code_link].
rewrite /slh_ideal_eucma_game /resolve /= coerce_kleisliE.
exact: rreflexivity_rule.
-
rewrite /shrincs_stateless_sign_body.
cbn [snd].
rewrite (code_link_scheme shrincs_prf_locations _ _ _
  (ltac:(rewrite /shrincs_prf_sign_body /shrincs_prf_randomizer
    /path_rom.shared_lookup; ssprove_valid))).
{
rewrite /shrincs_prf_sign_body /shrincs_prf_randomizer /path_rom.shared_lookup.
ssprove_valid.
}
exact: shrincs_stateless_sign_factor.
Qed.

Lemma r_shrincs_stateless_sign hedged q_s request :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) ⦄
    shrincs_prf_sign_body (fun _ => shrincs_prf_randomizer) hedged q_s request ≈
    code_link (shrincs_stateless_sign_body hedged q_s request)
      (slh_ideal_eucma_game hedged q_s true)
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.
Proof.
eapply r_transL.
-
apply rsymmetry.
eapply rpre_weaken_rule.
eapply rpost_weaken_rule; first exact: shrincs_stateless_sign_factor.
by move=> [v0 s0] [v1 s1] ->.
by move=> s0 s1 <-.
-
eapply r_transR.
+
apply rsymmetry.
eapply rpre_weaken_rule.
eapply rpost_weaken_rule; first exact: shrincs_stateless_local_factor.
by move=> [v0 s0] [v1 s1] ->.
by move=> s0 s1 <-.
+
eapply r_bind; first exact: r_shrincs_stateless_sign_prefix.
move=> st0 st1.
case: request => cm path.
case hv: (fxmss_sf_message_valid cm).
*
case: path.
--
rewrite /shrincs_stateless_local_tail.
cbn [fst snd].
rewrite hv.
exact: r_shrincs_stateless_sl_tail hv.
--
rewrite /shrincs_stateless_full_tail /shrincs_stateless_local_tail.
cbn [fst snd].
rewrite hv.
eapply rpre_weaken_rule; first exact: r_shrincs_stateless_sf_tail.
move=> s0 s1 [hi [h0 [h1 _]]].
split; last exact (conj h0 h1).
exact: shrincs_stateless_inv_slack hi.
*
rewrite /shrincs_stateless_full_tail /shrincs_stateless_local_tail.
cbn [fst snd].
rewrite hv.
apply r_ret.
move=> s0 s1 [hi _].
split; first reflexivity.
exact: shrincs_stateless_inv_slack hi.
Qed.
