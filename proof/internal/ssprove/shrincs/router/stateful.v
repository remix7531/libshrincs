(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateful

    Route the stateful forgery to the internal FXMSS experiment. Its public
    seed also seeds the locally simulated stateless signer. The router logs
    every signing attempt on either path and forwards one terminal forgery;
    a rejected candidate is replaced by an empty, unparsable signature. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  toolkit.sample_seq.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games instance
  bridge.model bridge.adapter bound.canonical prf.inputs prf.schedule.
From Shrincs.internal.ssprove.slh Require Import params model.xmss bridge.table.
From Shrincs.internal.ssprove.shrincs Require Import prf.inputs prf.schedule
  prf.sampling prf.substitution prf.model prf.message prf.experiment.
From mathcomp Require Import word_ssrZ word reals.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_stateful_st_loc := mkloc 3475
  (None : option (shrincs_prf_key_table × bytes 48)).
Definition shrincs_stateful_randomizers_loc := mkloc 3476
  (emptym : chMap (kh_M shrincs_khf_prf_msg) (bytes 16)).
Definition shrincs_stateful_log_loc := mkloc 3477
  ([::] : seq shrincs_message).
Definition shrincs_stateful_scnt_loc := mkloc 3478 (0 : nat).
Definition shrincs_stateful_hcnt_loc := mkloc 3479 (0 : nat).
Definition shrincs_stateful_done_loc := mkloc 3480 false.
Definition shrincs_stateful_locations : Locations := [fmap
  shrincs_stateful_st_loc; shrincs_stateful_randomizers_loc;
  shrincs_stateful_log_loc; shrincs_stateful_scnt_loc;
  shrincs_stateful_hcnt_loc; shrincs_stateful_done_loc].

Definition shrincs_stateful_stateless_schedule pp :=
  shrincs_slh_wots_prf_queries pp
    [:: (uint U8 0, 2 ^ 36); (uint U8 1, 2 ^ 27); (uint U8 2, 2 ^ 18);
      (uint U8 3, 2 ^ 9); (uint U8 4, 2 ^ 0)] (2 ^ 9) 35 ++
  shrincs_slh_prf_queries pp true (uint U8 0) (2 ^ 36) (2 ^ 9) (10 * 2 ^ 13).

Lemma shrincs_stateful_queries_split pp b d as_ layers encoded_layers
    leaves chains fors_layer fors_trees fors_leaves fors_secrets :
  [seq (uint U8 l.1, l.2) | l <- layers] = encoded_layers ->
  shrincs_prf_queries pp b d as_ encoded_layers leaves chains
    (uint U8 fors_layer) fors_trees fors_leaves fors_secrets =
  shrincs_fxmss_prf_queries pp b d as_ ++
    [seq shrincs_slh_prf_address_input pp a |
      a <- shrincs_slh_table_addresses layers leaves chains
        fors_layer fors_trees fors_leaves fors_secrets].
Proof.
move=> <-.
by rewrite /shrincs_prf_queries shrincs_slh_table_addresses_inputs.
Qed.

Definition shrincs_stateful_uniform_keys pp :=
  shrincs_prf_sample_table (shrincs_stateful_stateless_schedule pp).

Lemma shrincs_stateful_uniform_keys_valid (L : Locations) (I : Interface) pp :
  ValidCode L I (shrincs_stateful_uniform_keys pp).
Proof.
rewrite /shrincs_stateful_uniform_keys /shrincs_prf_sample_table.
eapply valid_bind.
- exact: sample_seq_valid.
- move=> xs; exact: valid_ret.
Qed.
#[export] Existing Instance shrincs_stateful_uniform_keys_valid.

Definition shrincs_stateful_gen_body (sp : shrincs_setup) : raw_code (bytes 48) :=
  #assert shrincs_setup_valid sp ;;
  st ← get shrincs_stateful_st_loc ;;
  #assert ~~ isSome st ;;
  done ← get shrincs_stateful_done_loc ;;
  #assert ~~ done ;;
  sf_pk ← call [ shrincs_fxmss_op_gen ] :
    { shrincs_fxmss_setup ~> bytes 48 } (sp, zeros 16) ;;
  let pp := slice sf_pk 0 16 in
  table ← shrincs_stateful_uniform_keys pp ;;
  let keys := shrincs_prf_stateless_keys pp table in
  let sl_root := shrincs_slh_xmss_node shrincs_slh_table pp keys
    (4, 0, 0) slh_xmss_height 0 in
  let pk := [tuple of pp ++ sl_root ++ slice sf_pk 32 16] in
  #put shrincs_stateful_st_loc := Some (table, pk) ;;
  ret pk.

Definition shrincs_stateful_randomizer (input : kh_M shrincs_khf_prf_msg) :
    raw_code (bytes 16) :=
  table ← get shrincs_stateful_randomizers_loc ;;
  match getm table input with
  | Some r => ret r
  | None =>
      r ← dBytes 16 ;;
      #put shrincs_stateful_randomizers_loc := setm table input r ;;
      ret r
  end.

Definition shrincs_stateful_sign_body (hedged : bool) (q_s : nat)
    (request : shrincs_message × 'bool) : raw_code ('option shrincs_signature) :=
  st ← getSome shrincs_stateful_st_loc ;;
  done ← get shrincs_stateful_done_loc ;;
  #assert ~~ done ;;
  count ← get shrincs_stateful_scnt_loc ;;
  #assert count < q_s ;;
  #put shrincs_stateful_scnt_loc := count.+1 ;;
  log ← get shrincs_stateful_log_loc ;;
  #put shrincs_stateful_log_loc := request.1 :: log ;;
  if fxmss_sf_message_valid request.1 then
    let pp := slice st.2 0 16 in
    let sl_root := slice st.2 16 16 in
    let sf_root := slice st.2 32 16 in
    if request.2 then
      random ← shrincs_prf_msg_randomness hedged pp ;;
      r ← shrincs_stateful_randomizer (shrincs_slh_prf_msg_input random
        (shrincs_sf_bound_message request.1.2 request.1.1 sf_root)) ;;
      ret (Some (shrincs_prf_stateless_signature pp sl_root sf_root st.1 r request.1))
    else
      call [ shrincs_fxmss_op_sign ] :
        { shrincs_fxmss_message ~> 'option shrincs_fxmss_bytes }
        (shrincs_fxmss_rom_embed_message sl_root request.1)
  else ret None.

Definition shrincs_stateful_hash_body (q_h : nat) (x : fxmss_sf_hash_input) :
    raw_code ('option (bytes 32)) :=
  done ← get shrincs_stateful_done_loc ;;
  #assert ~~ done ;;
  count ← get shrincs_stateful_hcnt_loc ;;
  #assert count < q_h ;;
  #put shrincs_stateful_hcnt_loc := count.+1 ;;
  call [ shrincs_fxmss_op_hash ] :
    { shrincs_fxmss_hmsg_input ~> 'option (bytes 32) }
    (shrincs_fxmss_rom_route_query x).

Definition shrincs_stateful_candidate
    (candidate : shrincs_message × shrincs_signature) :
    raw_code (shrincs_fxmss_message × shrincs_fxmss_bytes) :=
  st ← getSome shrincs_stateful_st_loc ;;
  done ← get shrincs_stateful_done_loc ;;
  #assert ~~ done ;;
  #put shrincs_stateful_done_loc := true ;;
  log ← get shrincs_stateful_log_loc ;;
  let cm := shrincs_fxmss_rom_embed_message (slice st.2 16 16) candidate.1 in
  ret (cm, if fxmss_sf_message_valid candidate.1 &&
    (candidate.1 \notin log) && isSome (shrincs_sf_parse candidate.2)
    then candidate.2 else [::]).

Definition shrincs_stateful_forge_body candidate : raw_code 'bool :=
  terminal_measure (shrincs_fxmss_message × shrincs_fxmss_bytes)
    shrincs_fxmss_op_forge (shrincs_stateful_candidate candidate).

Definition shrincs_R_stateful (hedged : bool) (q_s q_h : nat) :
    package I_forge shrincs_prf_interface.
Proof.
notypeclasses refine [package shrincs_stateful_locations;
  [ path_rom.GEN ] : { shrincs_setup ~> bytes 48 } (sp) {
    shrincs_stateful_gen_body sp };
  [ path_rom.SIGN ] : { shrincs_message × 'bool ~> 'option shrincs_signature } (q) {
    shrincs_stateful_sign_body hedged q_s q };
  [ path_rom.HASH ] : { fxmss_sf_hash_input ~> 'option (bytes 32) } (x) {
    shrincs_stateful_hash_body q_h x };
  [ path_rom.FORGE ] : { shrincs_message × shrincs_signature ~> 'bool } (c) {
    shrincs_stateful_forge_body c }
].
ssprove_valid.
all: unfold shrincs_stateful_gen_body, shrincs_stateful_sign_body,
  shrincs_stateful_hash_body, shrincs_stateful_forge_body,
  shrincs_stateful_candidate, shrincs_stateful_randomizer, terminal_measure.
all: ssprove_valid.
exact: shrincs_stateful_uniform_keys_valid.
Defined.

Lemma shrincs_stateful_resolve_forge hedged q_s q_h candidate :
  resolve (shrincs_R_stateful hedged q_s q_h)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate =
  shrincs_stateful_forge_body candidate.
Proof. by rewrite /shrincs_R_stateful /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_stateful_terminal hedged q_s q_h (A : nom_package) :
  terminal_adversary (shrincs_message × shrincs_signature) path_rom.FORGE A ->
  shrincs_fxmss_terminal (A ∘ shrincs_R_stateful hedged q_s q_h)%sep.
Proof.
move=> hA.
apply: (terminal_adversary_link _ _ path_rom.FORGE _ _ _
  shrincs_stateful_candidate hA).
exact: shrincs_stateful_resolve_forge.
Qed.

