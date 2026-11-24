(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.reduction

    Each reduction runs both signing paths using one shared PRF backend.
    Secret derivation visits the finite union schedule at generation; message
    randomizers query the combined family during signing and cache repeats.
    Neither reduction consumes a dummy key-initialization query. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.schedule prf.sampling
  prf.substitution prf.message prf.experiment.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_prf_keyed_keys pp (sp : shrincs_setup) : raw_code shrincs_prf_key_table :=
  sk ← dBytes 16 ;;
  ret (shrincs_prf_real_table pp sp.1 sp.2 sk).

Lemma shrincs_prf_keyed_keys_valid (L : Locations) (I : Interface) pp sp :
  ValidCode L I (shrincs_prf_keyed_keys pp sp).
Proof. rewrite /shrincs_prf_keyed_keys; ssprove_valid. Qed.

Definition shrincs_prf_keyed_randomizer kp m : raw_code (bytes 16) :=
  ret (kh_eval shrincs_khf_prf_msg kp m).

Lemma shrincs_prf_keyed_randomizer_valid (L : Locations) (I : Interface) kp m :
  ValidCode L I (shrincs_prf_keyed_randomizer kp m).
Proof. exact: valid_ret. Qed.

(** The keyed intermediate computes the typed signing model from both shared
    PRF keys. The bridge to the literal path experiment is a separate theorem. *)
Definition shrincs_keyed_game (hedged : bool) (q_s q_h : nat) (bit : bool) :
    game shrincs_prf_interface :=
  shrincs_prf_experiment [interface] shrincs_prf_keyed_keys (dBytes 16)
    shrincs_prf_keyed_randomizer
    (shrincs_prf_keyed_keys_valid shrincs_prf_locations [interface])
    (valid_scheme _ _ _ _ (prog_valid (dBytes 16))) (shrincs_prf_keyed_randomizer_valid shrincs_prf_locations [interface])
    hedged q_s q_h bit.

(** G1 samples the complete shared secret table once at the public seed and
    retains one message-PRF key for both paths. *)
Definition shrincs_sampledkey_game (hedged : bool) (q_s q_h : nat) (bit : bool) :
    game shrincs_prf_interface :=
  shrincs_prf_experiment [interface] shrincs_prf_uniform_keys (dBytes 16)
    shrincs_prf_keyed_randomizer
    (shrincs_prf_uniform_keys_valid shrincs_prf_locations [interface])
    (valid_scheme _ _ _ _ (prog_valid (dBytes 16))) (shrincs_prf_keyed_randomizer_valid shrincs_prf_locations [interface])
    hedged q_s q_h bit.

Definition shrincs_prf_oracle_keys pp (sp : shrincs_setup) :=
  shrincs_prf_derive_table (shrincs_prf_schedule pp sp.1 sp.2).

Lemma shrincs_prf_oracle_keys_valid pp sp :
  ValidCode shrincs_prf_locations (I_PRF_memo shrincs_khf_prf)
    (shrincs_prf_oracle_keys pp sp).
Proof. exact: shrincs_prf_derive_table_valid. Qed.

Definition shrincs_R_prf_memo (hedged : bool) (q_s q_h : nat) (bit : bool) :
    package (I_PRF_memo shrincs_khf_prf) shrincs_prf_interface :=
  shrincs_prf_experiment (I_PRF_memo shrincs_khf_prf)
    shrincs_prf_oracle_keys (dBytes 16) shrincs_prf_keyed_randomizer
    shrincs_prf_oracle_keys_valid (valid_scheme _ _ _ _ (prog_valid (dBytes 16)))
    (shrincs_prf_keyed_randomizer_valid shrincs_prf_locations (I_PRF_memo shrincs_khf_prf))
    hedged q_s q_h bit.

Definition shrincs_R_prf hedged q_s q_h bit : nom_package :=
  shrincs_R_prf_memo hedged q_s q_h bit ∘
    R_prf_memo shrincs_khf_prf shrincs_prf_budget.

Lemma shrincs_prf_oracle_randomizer_valid (kp : bytes 16) m :
  ValidCode shrincs_prf_locations (I_PRF_memo shrincs_khf_prf_msg)
    ((fun _ => shrincs_prf_msg_query) kp m).
Proof. rewrite /shrincs_prf_msg_query; ssprove_valid. Qed.

Definition shrincs_R_prf_msg_memo (hedged : bool) (q_s q_h : nat) (bit : bool) :
    package (I_PRF_memo shrincs_khf_prf_msg) shrincs_prf_interface :=
  shrincs_prf_experiment (I_PRF_memo shrincs_khf_prf_msg)
    shrincs_prf_uniform_keys (ret (zeros 16)) (fun _ => shrincs_prf_msg_query)
    (shrincs_prf_uniform_keys_valid shrincs_prf_locations (I_PRF_memo shrincs_khf_prf_msg))
    (valid_ret _ _ _) shrincs_prf_oracle_randomizer_valid
    hedged q_s q_h bit.

Definition shrincs_R_prf_msg hedged q_s q_h bit : nom_package :=
  shrincs_R_prf_msg_memo hedged q_s q_h bit ∘ R_prf_memo shrincs_khf_prf_msg q_s.
