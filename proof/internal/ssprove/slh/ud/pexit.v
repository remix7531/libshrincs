(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.pexit

    The exit of the WOTS branch in the world [P]: a forged chain that
    recovers the honest end below the honest digit either collides with the
    honest chain at a position from the honest digit up, or hits the override
    entry through a preimage. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots bridge.table bridge.model games wots.classes sampling.th_form
  ud.model.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Local Opaque shrincs_slh_sha256_hash.

Lemma wots_step_Th pp a i k (x : bytes 16) :
  shrincs_slh_sha256_hash pp (shrincs_slh_wots_hash_address a i k) [:: x] =
  Th pp (slh_wots_hash_tweak a i k) (tval x).
Proof.
exact: (shrincs_slh_sha256_hash_Th pp (shrincs_slh_wots_hash_address a i k)
  [:: x] (erefl : slh_hash_tag (shrincs_slh_wots_hash_address a i k) = true)).
Qed.

Local Opaque shrincs_slh_chain.

Definition pF (a : shrincs_slh_coord) :
    slh_PP shrincs_slh_table -> nat -> nat -> slh_N shrincs_slh_table ->
    slh_N shrincs_slh_table :=
  fun pp i j x => slh_hash shrincs_slh_table pp (shrincs_slh_wots_hash_address a i j) [:: x].

Definition pext pp a i (x yv : bytes 16) d' d : ccase (slh_N shrincs_slh_table) :=
  chain_extractc (slh_PP shrincs_slh_table) (slh_N shrincs_slh_table)
    slh_chain_base (pF a) pp i x d' yv d slh_chain_base.-1.

Lemma chain_exit pp a i (x yv : bytes 16) d' d :
  d' < d -> d < slh_chain_base ->
  shrincs_slh_chain shrincs_slh_table pp a i x d' (slh_chain_base.-1 - d') =
  shrincs_slh_chain shrincs_slh_table pp a i yv d (slh_chain_base.-1 - d) ->
  match pext pp a i x yv d' d with
  | ChainColl k u v =>
      [/\ d <= k, k < slh_chain_base.-1,
        v = shrincs_slh_chain shrincs_slh_table pp a i yv d (k - d), u != v &
        Th pp (slh_wots_hash_tweak a i k) (tval u) =
        Th pp (slh_wots_hash_tweak a i k) (tval v)]
  | ChainMeet =>
      Th pp (slh_wots_hash_tweak a i d.-1)
        (tval (shrincs_slh_chain shrincs_slh_table pp a i x d' (d.-1 - d'))) = yv
  end.
Proof.
move=> hlt hd hch.
have hfc := forgery_cases (slh_PP shrincs_slh_table) (slh_N shrincs_slh_table)
  slh_chain_base (pF a) pp i d yv d' x hlt hd hch.
rewrite /pext.
case hx: (chain_extractc (slh_PP shrincs_slh_table) (slh_N shrincs_slh_table)
  slh_chain_base (pF a) pp i x d' yv d slh_chain_base.-1) => [k u v|].
- rewrite hx in hfc.
  case: hfc => /andP [hdk hk15] hv hne hfeq.
  have hk16 : k < slh_chain_base := ltn_trans hk15 (ltnSn _).
  by rewrite !FcE // in hfeq.
- rewrite hx in hfc.
  have hd1 : d.-1 < slh_chain_base.-1.
  { have hdpos : 0 < d := leq_ltn_trans (leq0n d') hlt.
    by rewrite prednK // -ltnS (ltn_predK hd) ltnS. }
  have hpre := forgery_pre_preimage (slh_PP shrincs_slh_table)
    (slh_N shrincs_slh_table) slh_chain_base (pF a) pp i d yv x d' hlt hfc.
  rewrite FcE in hpre; first by exact: leq_trans hd1 (leq_pred _).
  by rewrite -hpre -wots_step_Th.
Qed.
