(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.experiment

    The full experiment after secret derivation is represented by a shared
    finite table. Both paths use the same public seed and a single tagged
    randomizer interface. The post-PRF endpoint samples independent secrets
    and maintains one persistent random-function table for both paths.
    Signing attempts are charged and logged before domain refusal; the
    terminal verifier completes before the experiment bit gates its result. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import shape prf.inputs.
From Shrincs.internal.ssprove.shrincs Require Import prf.inputs prf.schedule
  prf.sampling prf.model prf.message.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_prf_key_table : choice_type :=
  chMap (kh_M shrincs_khf_prf) (bytes 16).
Definition shrincs_prf_state : choice_type :=
  shrincs_prf_key_table × (bytes 16 × (bytes 48 × (shrincs_setup × 'nat))).
Definition shrincs_prf_st_loc := mkloc 3350 (None : option shrincs_prf_state).
Definition shrincs_prf_randomizers_loc := mkloc 3351
  (emptym : chMap (kh_M shrincs_khf_prf_msg) (bytes 16)).
Definition shrincs_prf_log_loc := path_rom.ps_log_loc (shrincs_rom_scheme false).
Definition shrincs_prf_rom_loc := path_rom.ps_rom_loc (shrincs_rom_scheme false).
Definition shrincs_prf_locations : Locations :=
  [fmap shrincs_prf_st_loc; shrincs_prf_randomizers_loc;
    shrincs_prf_log_loc; shrincs_prf_rom_loc;
    path_rom.ps_scnt_loc; path_rom.ps_hcnt_loc; path_rom.ps_done_loc].
Definition shrincs_prf_interface := path_rom.I_EUCMA (shrincs_rom_scheme false).

Definition shrincs_prf_uniform_keys pp (sp : shrincs_setup) :=
  shrincs_prf_sample_table (shrincs_prf_schedule pp sp.1 sp.2).

Lemma shrincs_prf_uniform_keys_valid (L : Locations) (I : Interface) pp sp :
  ValidCode L I (shrincs_prf_uniform_keys pp sp).
Proof.
rewrite /shrincs_prf_uniform_keys /shrincs_prf_sample_table.
ssprove_valid.
exact: sample_seq_valid.
Qed.
#[export] Existing Instance shrincs_prf_uniform_keys_valid.

Definition shrincs_prf_randomizer (m : kh_M shrincs_khf_prf_msg) : raw_code (bytes 16) :=
  table ← get shrincs_prf_randomizers_loc ;;
  match getm table m with
  | Some r => ret r
  | None =>
      r ← dBytes 16 ;;
      #put shrincs_prf_randomizers_loc := setm table m r ;;
      ret r
  end.

Section Experiment.
Variable keys : bytes 16 -> shrincs_setup -> raw_code shrincs_prf_key_table.
Variable msgkey : raw_code (bytes 16).
Variable randomizer : bytes 16 -> kh_M shrincs_khf_prf_msg -> raw_code (bytes 16).

Definition shrincs_prf_gen_body (sp : shrincs_setup) : raw_code (bytes 48) :=
  #assert shrincs_setup_valid sp ;;
  st ← get shrincs_prf_st_loc ;;
  #assert ~~ isSome st ;;
  done ← get path_rom.ps_done_loc ;;
  #assert ~~ done ;;
  pp ← dBytes 16 ;;
  table ← keys pp sp ;;
  kp ← msgkey ;;
  match shrincs_prf_public_key pp sp.1 sp.2 table with
  | Some pk =>
      #put shrincs_prf_st_loc := Some (table, (kp, (pk, (sp, 0)))) ;;
      ret pk
  | None => fail
  end.

Definition shrincs_prf_sign_body (hedged : bool) (q_s : nat)
    (request : shrincs_message × 'bool) : raw_code ('option shrincs_signature) :=
  st ← getSome shrincs_prf_st_loc ;;
  done ← get path_rom.ps_done_loc ;;
  #assert ~~ done ;;
  count ← get path_rom.ps_scnt_loc ;;
  #assert count < q_s ;;
  #put path_rom.ps_scnt_loc := count.+1 ;;
  log ← get shrincs_prf_log_loc ;;
  #put shrincs_prf_log_loc := request.1 :: log ;;
  if fxmss_sf_message_valid request.1 then
    let: (table, (kp, (pk, (sp, next)))) := st in
    let pp := slice pk 0 16 in
    let sl_root := slice pk 16 16 in
    let sf_root := slice pk 32 16 in
    if request.2 then
      random ← shrincs_prf_msg_randomness hedged pp ;;
      r ← randomizer kp (shrincs_slh_prf_msg_input random
        (shrincs_sf_bound_message request.1.2 request.1.1 sf_root)) ;;
      ret (Some (shrincs_prf_stateless_signature pp sl_root sf_root table r request.1))
    else
      match shrincs_fxmss_select_leaf sp.1 sp.2 next with
      | None => ret None
      | Some a =>
          #put shrincs_prf_st_loc := Some (table, (kp, (pk, (sp, next.+1)))) ;;
          let payload := shrincs_sf_bound_message request.1.2 request.1.1 sl_root in
          r ← randomizer kp (shrincs_fxmss_prf_msg_input pp a payload) ;;
          md ← path_rom.shared_lookup (shrincs_rom_scheme false)
            (r, ((pp, sf_root),
              ((Z.to_nat (wunsigned a.1), Z.to_nat (wunsigned a.2)), payload))) ;;
          ret (shrincs_prf_stateful_signature pp sp.1 sp.2 table a r md)
      end
  else ret None.
End Experiment.

Definition shrincs_prf_check_body (candidate : shrincs_message × shrincs_signature) :
    raw_code 'bool :=
  st ← getSome shrincs_prf_st_loc ;;
  done ← get path_rom.ps_done_loc ;;
  #assert ~~ done ;;
  #put path_rom.ps_done_loc := true ;;
  log ← get shrincs_prf_log_loc ;;
  if fxmss_sf_message_valid candidate.1 then
    let pk := st.2.2.1 in
    md ← path_rom.optional_lookup (shrincs_rom_scheme false)
      (fxmss_sf_verify_query pk candidate.1 candidate.2) ;;
    ret (shrincs_verify_finish pk candidate.1 candidate.2 md &&
      (candidate.1 \notin log))
  else ret false.

Definition shrincs_prf_forge_body (bit : bool) candidate : raw_code 'bool :=
  verdict ← shrincs_prf_check_body candidate ;;
  ret (bit && verdict).

Definition shrincs_prf_experiment (I : Interface)
    (keys : bytes 16 -> shrincs_setup -> raw_code shrincs_prf_key_table)
    (msgkey : raw_code (bytes 16))
    (randomizer : bytes 16 -> kh_M shrincs_khf_prf_msg -> raw_code (bytes 16))
    (vk : forall pp sp, ValidCode shrincs_prf_locations I (keys pp sp))
    (vp : ValidCode shrincs_prf_locations I msgkey)
    (vr : forall kp m, ValidCode shrincs_prf_locations I (randomizer kp m))
    (hedged : bool) (q_s q_h : nat) (bit : bool) : package I shrincs_prf_interface.
Proof.
notypeclasses refine [package shrincs_prf_locations;
  [ path_rom.GEN ] : { shrincs_setup ~> bytes 48 } (sp) {
    shrincs_prf_gen_body keys msgkey sp };
  [ path_rom.SIGN ] : { shrincs_message × 'bool ~> 'option shrincs_signature } (q) {
    shrincs_prf_sign_body randomizer hedged q_s q };
  [ path_rom.HASH ] : { fxmss_sf_hash_input ~> 'option (bytes 32) } (x) {
    path_rom.hash_body (shrincs_rom_scheme false) q_h x };
  [ path_rom.FORGE ] : { shrincs_message × shrincs_signature ~> 'bool } (c) {
    shrincs_prf_forge_body bit c }
].
ssprove_valid.
all: unfold shrincs_prf_gen_body, shrincs_prf_sign_body, shrincs_prf_forge_body,
  shrincs_prf_check_body, path_rom.hash_body, path_rom.optional_lookup,
  path_rom.shared_lookup.
all: ssprove_valid.
Defined.

Lemma shrincs_prf_randomizer_valid (I : Interface) (kp : bytes 16) m :
  ValidCode shrincs_prf_locations I ((fun _ => shrincs_prf_randomizer) kp m).
Proof.
rewrite /shrincs_prf_randomizer.
ssprove_valid.
Qed.

(** The G2 endpoint uses uniform secrets for the complete disjoint union of
    stateful and stateless inputs. One tagged random-function table serves
    both message-randomizer members. H_msg_sf alone uses the shared ROM;
    H_msg_sl and both verification paths retain the literal specification. *)
Definition shrincs_post_prf_game (hedged : bool) (q_s q_h : nat) (bit : bool) :
    game shrincs_prf_interface :=
  shrincs_prf_experiment [interface] shrincs_prf_uniform_keys (ret (zeros 16))
    (fun _ => shrincs_prf_randomizer)
    (shrincs_prf_uniform_keys_valid shrincs_prf_locations [interface])
    (valid_ret _ _ _) (shrincs_prf_randomizer_valid [interface])
    hedged q_s q_h bit.

Lemma shrincs_prf_resolve_forge I keys msgkey randomizer vk vp vr hedged q_s q_h bit candidate :
  resolve (shrincs_prf_experiment I keys msgkey randomizer vk vp vr hedged q_s q_h bit)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate =
  shrincs_prf_forge_body bit candidate.
Proof. by rewrite /shrincs_prf_experiment /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_prf_resolve_gen I keys msgkey randomizer vk vp vr hedged q_s q_h bit sp :
  resolve (shrincs_prf_experiment I keys msgkey randomizer vk vp vr hedged q_s q_h bit)
    (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp =
  shrincs_prf_gen_body keys msgkey sp.
Proof. by rewrite /shrincs_prf_experiment /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_prf_resolve_sign I keys msgkey randomizer vk vp vr hedged q_s q_h bit q :
  resolve (shrincs_prf_experiment I keys msgkey randomizer vk vp vr hedged q_s q_h bit)
    (mkopsig path_rom.SIGN (shrincs_message × 'bool) ('option shrincs_signature)) q =
  shrincs_prf_sign_body randomizer hedged q_s q.
Proof. by rewrite /shrincs_prf_experiment /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_prf_resolve_hash I keys msgkey randomizer vk vp vr hedged q_s q_h bit x :
  resolve (shrincs_prf_experiment I keys msgkey randomizer vk vp vr hedged q_s q_h bit)
    (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) x =
  path_rom.hash_body (shrincs_rom_scheme false) q_h x.
Proof. by rewrite /shrincs_prf_experiment /resolve /= coerce_kleisliE. Qed.
