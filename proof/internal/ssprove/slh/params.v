(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.params

    The stateless model shares a hash interface and fixed signature dimensions.
    Its hash functions have no algebraic or cryptographic assumptions. *)

From Shrincs.internal.ssprove.lib Require Import prelude.

Unset Implicit Arguments.

Definition slh_chain_count : nat := 35.
Definition slh_chain_base : nat := 16.
Definition slh_xmss_height : nat := 9.
Definition slh_layer_count : nat := 5.
Definition slh_fors_height : nat := 13.
Definition slh_fors_count : nat := 10.

Definition shrincs_slh_coord := (nat * nat * nat)%type.
Definition shrincs_slh_address := (nat * nat * nat * nat * nat * nat)%type.

Record slh_params := {
  slh_PP : choice_type;
  slh_N : choice_type;
  slh_Key : choice_type;
  slh_hash : slh_PP -> shrincs_slh_address -> seq slh_N -> slh_N;
  slh_prf : slh_PP -> slh_Key -> shrincs_slh_address -> slh_N;
  slh_encode : slh_N -> slh_chain_count.-tuple 'I_slh_chain_base
}.

Definition shrincs_slh_wots_signature (P : slh_params) :=
  slh_chain_count.-tuple (slh_N P).
Definition shrincs_slh_xmss_signature (P : slh_params) :=
  (shrincs_slh_wots_signature P * slh_xmss_height.-tuple (slh_N P))%type.
Definition shrincs_slh_fors_signature (P : slh_params) :=
  slh_fors_count.-tuple (slh_N P * slh_fors_height.-tuple (slh_N P))%type.
Definition shrincs_slh_hypertree_signature (P : slh_params) :=
  slh_layer_count.-tuple (shrincs_slh_xmss_signature P).
