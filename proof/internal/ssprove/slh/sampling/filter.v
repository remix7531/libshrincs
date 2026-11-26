(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.sampling.filter

    The stateless endpoint with a terminal filter. The filtered game answers
    CHECK like the endpoint but additionally requires a pure predicate of the
    keys, the public key, the message and the signature. The reductions of the
    stateless hops exclude one forgery class per filter. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model
  bridge.table games.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_filter : Type :=
  shrincs_slh_secret_table -> slh_public_key -> slh_message -> slh_signature -> bool.

Definition slh_accept (K : slh_filter)
    (st : shrincs_slh_secret_table * slh_public_key) (log : seq slh_message)
    (candidate : slh_message * slh_signature) : bool :=
  slh_message_valid candidate.1 && (candidate.1 \notin log) &&
  slh_dsa_verify candidate.1.2 candidate.2 candidate.1.1 st.2.1 st.2.2 &&
  K st.1 st.2 candidate.1 candidate.2.

Definition slh_filtered_check (K : slh_filter)
    (candidate : slh_message * slh_signature) : raw_code 'bool :=
  st ← getSome slh_state_loc ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  log ← get slh_log_loc ;;
  #put slh_done_loc := true ;;
  ret (slh_accept K st log candidate).

Definition slh_filtered_game (hedged : bool) (q_s : nat) (K : slh_filter) :
    game slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_gen_body };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_sign_body hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_filtered_check K c }
].
ssprove_valid.
all: unfold slh_gen_body, slh_sign_body, slh_filtered_check, slh_randomizer.
all: ssprove_valid.
exact: slh_sample_keys_valid.
Defined.
