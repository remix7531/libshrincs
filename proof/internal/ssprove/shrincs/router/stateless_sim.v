(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateless_sim

    Coupling the full post-PRF experiment with the stateless router and
    its ideal-key SLH endpoint. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules chain.ud games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import games instance scheme model.wire
  prf.inputs prf.schedule bridge.model bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.model
  prf.inputs prf.substitution prf.sampling prf.schedule router.split router.stateless.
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

Lemma r_shrincs_stateless_gen_draws q_s pp b d sf_addresses sl_addresses :
  let sf_inputs := shrincs_fxmss_prf_queries pp b (uint U8 d) sf_addresses in
  let sl_inputs := [seq shrincs_slh_prf_address_input pp a | a <- sl_addresses] in
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) /\
      get_heap s0 shrincs_prf_st_loc = None ⦄
    (sf_keys ← sample_seq (dBytes 16) (size sf_inputs) ;;
     sl_keys ← sample_seq (dBytes 16) (size sl_inputs) ;;
     let table := unionm (shrincs_prf_table sf_inputs sf_keys)
       (shrincs_prf_table sl_inputs sl_keys) in
     match shrincs_prf_public_key pp b d table with
     | Some pk =>
         #put shrincs_prf_st_loc := Some (table, (zeros 16, (pk, ((b,d),0)))) ;;
         ret pk
     | None => fail
     end) ≈
    (sl_keys ← sample_seq (dBytes 16) (size sl_inputs) ;;
     let sl := shrincs_prf_table sl_inputs sl_keys in
     let keys := shrincs_prf_stateless_keys pp sl in
     let root := slh_model_root pp keys in
     #put slh_state_loc := Some (keys, (pp,root)) ;;
     sf_keys ← sample_seq (dBytes 16) (size sf_inputs) ;;
     let sf := shrincs_prf_table sf_inputs sf_keys in
     match shrincs_fxmss_node shrincs_fxmss_sha256
       (shrincs_prf_stateful_keys pp b (uint U8 d) sf)
       (uint U64 0) (uint U8 255) pp b (uint U8 d) with
     | Some sf_root =>
         let pk : bytes 48 := [tuple of pp ++ root ++ sf_root] in
         #put shrincs_prf_st_loc := Some (sf, (zeros 16, (pk, ((b,d),0)))) ;;
         ret pk
     | None => fail
     end)
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.

Proof.
move=> sf_inputs sl_inputs.
eapply r_transL.
- eapply r_swap_scheme_scheme.
  + exact: sample_seq_valid.
  + exact: sample_seq_valid.
- eapply r_scheme_bind; first exact: sample_seq_valid.
  move=> sl_keys.
  cbv beta zeta.
  eapply (@r_put_rhs (bytes 48) (bytes 48) slh_state_loc _ _ _
    (fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) /\
      get_heap s0 shrincs_prf_st_loc = None)).
  eapply r_scheme_bind; first exact: sample_seq_valid.
  move=> sf_keys.
  cbv beta zeta.
  rewrite (@shrincs_stateless_public_key_union pp b d
    sf_addresses sl_addresses sf_keys sl_keys).
  case: (shrincs_fxmss_node shrincs_fxmss_sha256
    (shrincs_prf_stateful_keys pp b (uint U8 d) (shrincs_prf_table sf_inputs sf_keys))
    (uint U64 0) (uint U8 255) pp b (uint U8 d)) => [sf_root|].
  + eapply r_put_lhs.
    eapply r_put_rhs.
    apply r_ret.
    move=> s0 s1 h.
    case: h => s1' [h ->].
    case: h => s0' [h ->].
    case: h => s1'' [[hi hn] ->].
    split; first reflexivity.
    apply: shrincs_stateless_inv_gen hi hn _.
    exact (@shrincs_stateless_state_gen pp b d sf_addresses sl_addresses
      sf_keys sl_keys (slh_model_root pp (shrincs_prf_stateless_keys pp
        (shrincs_prf_table sl_inputs sl_keys))) sf_root).
  + exact: r_fail.
Qed.
