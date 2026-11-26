(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.wots.hops

    The WOTS-TW hops of the stateless endpoint, for an arbitrary terminal
    filter [K]. The first removes forgeries whose first inconsistent node is a
    collision at a chain step; the second removes those that collide at a
    type-1 compression. Each costs the advantage against the static
    target-collision game of its class with the displayed cap. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params games wots.classes wots.schedule
  wots.universe wots.chain_hop wots.pk_hop.
From Shrincs.internal.ssprove.slh.sampling Require Import filter hop hop_perfect.

Import PackageNotation.
#[local] Open Scope package_scope.

Local Opaque leaves_trace leaves_prog slh_wots_keys slh_wots_count.

Theorem slh_chain_hop_advantage (hedged : bool) (q_s : nat) (K : slh_filter)
    (A : adversary slh_interface) :
  Adv (slh_filtered_game hedged q_s K)
    (slh_filtered_game hedged q_s (slh_hybrid chain_hop K false)) A =
  AdvOf (smtcr.SMTCR_game shrincs_thf slh_wots_hash_class
    (slh_wots_count * (slh_chain_count * slh_chain_base)))
    (A ∘ R_slh_tcr chain_hop chain_hop_ok hedged q_s K).
Proof. exact: (slh_hop_advantage chain_hop chain_hop_ok hedged q_s K A). Qed.

Theorem slh_pk_hop_advantage (hedged : bool) (q_s : nat) (K : slh_filter)
    (A : adversary slh_interface) :
  Adv (slh_filtered_game hedged q_s K)
    (slh_filtered_game hedged q_s (slh_hybrid pk_hop K false)) A =
  AdvOf (smtcr.SMTCR_game shrincs_thf slh_wots_pk_class slh_wots_count)
    (A ∘ R_slh_tcr pk_hop pk_hop_ok hedged q_s K).
Proof. exact: (slh_hop_advantage pk_hop pk_hop_ok hedged q_s K A). Qed.
