(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateless_oracles

    Oracle simulations for the stateless router and its ideal-key SLH
    endpoint, preserving the shared ROM and all-attempt signing log. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules chain.ud games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import games instance scheme model.wire
  prf.inputs prf.schedule bridge.model bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.model
  prf.inputs prf.substitution prf.sampling prf.schedule router.split router.stateless router.stateless_sim.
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

Lemma shrincs_stateless_inv_put_public q_s slack (l : Location) (v : l) :
  l.1 \in [:: path_rom.ps_hcnt_loc.1; shrincs_prf_rom_loc.1] ->
  put_pre_cond l v (shrincs_stateless_inv q_s slack).
Proof.
move=> hl.
rewrite /shrincs_stateless_inv.
apply: put_pre_cond_conj.
- apply: shrincs_stateless_core_inv_put.
  move: hl; rewrite !in_cons in_nil orbF.
  case/orP=> /eqP ->; reflexivity.
- apply: put_pre_cond_rel_app.
  move: hl; rewrite !in_cons in_nil orbF.
  case/orP=> /eqP ->; reflexivity.
Qed.

Lemma r_shrincs_stateless_hash q_s q_h x :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) ⦄
    path_rom.hash_body (shrincs_rom_scheme false) q_h x ≈
    path_rom.hash_body (shrincs_rom_scheme false) q_h x
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.
Proof.
rewrite /path_rom.hash_body.
ssprove_sync.
{ move=> s0 s1 [[[[[hi hs] hr] hl] hc] hd].
  exact: hi path_rom.ps_done_loc (ltac:(fmap_solve)). }
move=> done.
apply: (r_reflexivity_alt (L := [fmap path_rom.ps_hcnt_loc; shrincs_prf_rom_loc])
  (shrincs_stateless_inv q_s 0)).
- rewrite /path_rom.shared_lookup.
  ssprove_valid.
- move=> l hl s0 s1 [[[[[hi hs] hr] hlog] hc] hd].
  apply: hi.
  by fmap_invert hl; fmap_solve.
- move=> l v hl.
  apply: shrincs_stateless_inv_put_public.
  by fmap_invert hl.
Qed.
