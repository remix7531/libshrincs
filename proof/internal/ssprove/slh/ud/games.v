(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.games

    The hybrid endpoints of the UD ladder. Hybrid [s] samples the override
    values together with the keys, publishes the root of the hybrid tree and
    signs with the hybrid chains. The filtered check is that of the real
    endpoint, so a filter can inspect the keys (including the overrides). *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs.internal.ssprove.slh Require Import params model.address model.xmss
  model.fors model.hypertree model.signature bridge.model bridge.table games
  wots.classes wots.schedule sampling.filter ud.model.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(** The chains of the virtual hypertree, key-major. *)
Definition ud_chains : seq (shrincs_slh_coord * nat) :=
  flatten [seq [seq (a, i) | i <- iota 0 slh_chain_count] | a <- slh_wots_keys].

(** The override addresses of position [n]: one per chain. *)
Definition ud_block (n : nat) : seq shrincs_slh_secret_address :=
  [seq ud_address ai.1 ai.2 n | ai <- ud_chains].

(** The override addresses, one block of all chains per position [1..m]. *)
Definition slh_ud_schedule (m : nat) : seq shrincs_slh_secret_address :=
  flatten [seq ud_block n | n <- iota 1 m].

Lemma slh_ud_schedule_succ m :
  slh_ud_schedule m.+1 = slh_ud_schedule m ++ ud_block m.+1.
Proof.
rewrite /slh_ud_schedule.
have -> : iota 1 m.+1 = rcons (iota 1 m) m.+1.
{ have e := iotaD 1 m 1.
  rewrite addn1 in e.
  by rewrite e /= -cats1 add1n. }
by rewrite map_rcons flatten_rcons.
Qed.

Definition slh_ud_model_sign (s : nat) (keys : shrincs_slh_secret_table)
    (pk : slh_public_key) (cm : slh_message) (R : bytes 16) : slh_signature :=
  let: (md, tree, leaf) := slh_dsa_digest_message R pk.1 pk.2 (slh_frame cm) in
  let ti := Z.to_nat (wunsigned tree) in
  let li := Z.to_nat (wunsigned leaf) in
  let a := (0, ti, li) in
  let indices := shrincs_slh_sha256_fors_indices md in
  let fs := shrincs_slh_fors_sign shrincs_slh_table pk.1 keys a indices in
  let node := shrincs_slh_fors_recover shrincs_slh_table pk.1 a indices fs in
  let hs := ud_hypertree_sign s (ud_lookup keys) keys pk.1 (ti * 2 ^ slh_xmss_height + li) node in
  R ++ shrincs_slh_encode_fors fs ++ shrincs_slh_encode_hypertree hs.

Definition slh_ud_gen_body (s : nat) : raw_code slh_public_key :=
  st ← get slh_state_loc ;;
  #assert ~~ isSome st ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  pp ← dBytes 16 ;;
  keys ← slh_sample_keys (slh_secret_schedule ++ slh_ud_schedule s) ;;
  let pk := (pp, ud_root s (ud_lookup keys) keys pp) in
  #put slh_state_loc := Some (keys, pk) ;;
  ret pk.

Definition slh_ud_sign_rest (hedged : bool) (q_s : nat) (cm : slh_message)
    (pk : slh_public_key) (signf : bytes 16 -> slh_signature) :
    raw_code ('option slh_signature) :=
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  count ← get slh_count_loc ;;
  #assert (count < q_s) ;;
  #put slh_count_loc := count.+1 ;;
  log ← get slh_log_loc ;;
  #put slh_log_loc := cm :: log ;;
  if slh_message_valid cm then
    random ← (if hedged then (dBytes 16 : raw_code (bytes 16)) else ret pk.1) ;;
    R ← slh_randomizer (false, random ++ slh_frame cm) ;;
    ret (Some (signf R))
  else ret None.

Definition slh_ud_sign_body (s : nat) (hedged : bool) (q_s : nat)
    (cm : slh_message) : raw_code ('option slh_signature) :=
  st ← getSome slh_state_loc ;;
  slh_ud_sign_rest hedged q_s cm st.2 (slh_ud_model_sign s st.1 st.2 cm).

(** The view of a hybrid world: for every virtual WOTS instance its chain
    ends, its honest message and its honest signature values. *)
Definition slh_view : Type :=
  shrincs_slh_coord ->
  seq (bytes 16) * bytes 16 * shrincs_slh_wots_signature shrincs_slh_table.

Definition slh_ud_view (s : nat) (keys : shrincs_slh_secret_table) (pp : bytes 16) :
    slh_view :=
  fun a =>
    let m := ud_msg s (ud_lookup keys) keys pp a.1.1
      (a.1.2 * 2 ^ slh_xmss_height + a.2) in
    (ud_ends s (ud_lookup keys) keys pp a m, m,
     ud_wots_sign s (ud_lookup keys) keys pp a m).

(** A view filter inspects the view and the public data only, never the keys. *)
Definition slh_view_filter : Type :=
  slh_view -> slh_public_key -> slh_message -> slh_signature -> bool.

Definition slh_ud_accept (s : nat) (V : slh_view_filter)
    (st : shrincs_slh_secret_table * slh_public_key) (log : seq slh_message)
    (candidate : slh_message * slh_signature) : bool :=
  slh_message_valid candidate.1 && (candidate.1 \notin log) &&
  slh_dsa_verify candidate.1.2 candidate.2 candidate.1.1 st.2.1 st.2.2 &&
  V (slh_ud_view s st.1 st.2.1) st.2 candidate.1 candidate.2.

Definition slh_ud_check_rest (acc : seq slh_message -> bool) :
    raw_code 'bool :=
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  log ← get slh_log_loc ;;
  #put slh_done_loc := true ;;
  ret (acc log).

Definition slh_ud_check (s : nat) (V : slh_view_filter)
    (candidate : slh_message * slh_signature) : raw_code 'bool :=
  st ← getSome slh_state_loc ;;
  slh_ud_check_rest (fun log => slh_ud_accept s V st log candidate).

Definition slh_ud_game (hedged : bool) (q_s : nat) (s : nat) (V : slh_view_filter) :
    game slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_ud_gen_body s };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_ud_sign_body s hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_ud_check s V c }
].
ssprove_valid.
all: unfold slh_ud_gen_body, slh_ud_sign_body, slh_ud_sign_rest, slh_ud_check,
  slh_ud_check_rest, slh_randomizer.
all: ssprove_valid.
exact: slh_sample_keys_valid.
Defined.
