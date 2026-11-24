(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateless

    The stateless router obtains the public seed and stateless root from the
    ideal-key SLH endpoint. It samples only stateful secrets locally and binds
    each forwarded message to the resulting stateful root. The shared local
    attempt counter and original-message log cover both signing paths. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import games instance scheme model.wire
  prf.schedule bridge.model.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.model
  prf.substitution prf.sampling router.split.
From Shrincs.internal.ssprove.slh Require Import games.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_stateless_gen_body (sp : shrincs_setup) : raw_code (bytes 48) :=
  #assert shrincs_setup_valid sp ;;
  st ← get shrincs_prf_st_loc ;;
  #assert ~~ isSome st ;;
  done ← get path_rom.ps_done_loc ;;
  #assert ~~ done ;;
  sl_pk ← op (mkopsig slh_GEN 'unit slh_public_key) ⋅ tt ;;
  table ← shrincs_prf_sample_table
    (shrincs_fxmss_prf_queries sl_pk.1 sp.1 (uint U8 sp.2)
      (shrincs_fxmss_schedule sp)) ;;
  match shrincs_fxmss_node shrincs_fxmss_sha256
    (shrincs_prf_stateful_keys sl_pk.1 sp.1 (uint U8 sp.2) table)
    (uint U64 0) (uint U8 255) sl_pk.1 sp.1 (uint U8 sp.2) with
  | Some sf_root =>
      let pk : bytes 48 := [tuple of sl_pk.1 ++ sl_pk.2 ++ sf_root] in
      #put shrincs_prf_st_loc := Some (table, (zeros 16, (pk, (sp, 0)))) ;;
      ret pk
  | None => fail
  end.

Definition shrincs_stateless_sign_body (hedged : bool) (q_s : nat)
    (request : shrincs_message × 'bool) : raw_code ('option shrincs_signature) :=
  if request.2 then
    st ← getSome shrincs_prf_st_loc ;;
    done ← get path_rom.ps_done_loc ;;
    #assert ~~ done ;;
    count ← get path_rom.ps_scnt_loc ;;
    #assert count < q_s ;;
    #put path_rom.ps_scnt_loc := count.+1 ;;
    log ← get shrincs_prf_log_loc ;;
    #put shrincs_prf_log_loc := request.1 :: log ;;
    if fxmss_sf_message_valid request.1 then
      signature ← op (mkopsig slh_SIGN slh_message ('option slh_signature)) ⋅
        (shrincs_fxmss_rom_embed_message (slice st.2.2.1 32 16) request.1) ;;
      ret (omap (fun signature => uint U8 FXMSS_HEIGHT :: signature) signature)
    else ret None
  else shrincs_prf_sign_body (fun _ => shrincs_prf_randomizer) hedged q_s request.

(** Reuse the complete checker so filtered stateful candidates retain their
    ROM effects. Refusal uses an empty SLH signature, preserving one terminal
    CHECK for every admitted execution. *)
Definition shrincs_stateless_candidate_body
    (candidate : shrincs_message × shrincs_signature) :
    raw_code (slh_message × slh_signature) :=
  st ← getSome shrincs_prf_st_loc ;;
  verdict ← shrincs_prf_check_body candidate ;;
  ret (shrincs_fxmss_rom_embed_message (slice st.2.2.1 32 16) candidate.1,
    if verdict && shrincs_stateless_route candidate.2 then behead candidate.2
    else [::]).

Definition shrincs_stateless_check_body
    (candidate : shrincs_message × shrincs_signature) : raw_code 'bool :=
  slh_measure (shrincs_stateless_candidate_body candidate).

Definition shrincs_R_stateless (hedged : bool) (q_s q_h : nat) :
    package slh_interface shrincs_prf_interface.
Proof.
notypeclasses refine [package shrincs_prf_locations;
  [ path_rom.GEN ] : { shrincs_setup ~> bytes 48 } (sp) {
    shrincs_stateless_gen_body sp };
  [ path_rom.SIGN ] : { shrincs_message × 'bool ~> 'option shrincs_signature } (q) {
    shrincs_stateless_sign_body hedged q_s q };
  [ path_rom.HASH ] : { fxmss_sf_hash_input ~> 'option (bytes 32) } (x) {
    path_rom.hash_body (shrincs_rom_scheme false) q_h x };
  [ path_rom.FORGE ] : { shrincs_message × shrincs_signature ~> 'bool } (c) {
    shrincs_stateless_check_body c }
].
ssprove_valid.
all: unfold shrincs_stateless_gen_body, shrincs_stateless_sign_body,
  shrincs_stateless_check_body, shrincs_stateless_candidate_body, slh_measure,
  shrincs_prf_sign_body, shrincs_prf_check_body, path_rom.optional_lookup,
  shrincs_prf_randomizer, path_rom.hash_body, path_rom.shared_lookup.
all: ssprove_valid.
rewrite /shrincs_prf_sample_table.
ssprove_valid.
exact: sample_seq_valid.
Defined.

Lemma shrincs_stateless_frame sf_root cm :
  slh_frame (shrincs_fxmss_rom_embed_message sf_root cm) =
  shrincs_sf_bound_message cm.2 cm.1 sf_root.
Proof.
by rewrite /slh_frame /shrincs_fxmss_rom_embed_message /shrincs_sf_bound_message
  /= !catA.
Qed.

Lemma shrincs_stateless_signature pp sl_root sf_root tab random cm :
  shrincs_prf_stateless_signature pp sl_root sf_root tab random cm =
  uint U8 FXMSS_HEIGHT :: slh_model_sign (shrincs_prf_stateless_keys pp tab)
    (pp, sl_root) (shrincs_fxmss_rom_embed_message sf_root cm) random.
Proof.
rewrite /shrincs_prf_stateless_signature /slh_model_sign shrincs_stateless_frame.
case: slh_dsa_digest_message => [[md tree] leaf].
by rewrite shrincs_fxmss_spec_int_to_byte.
Qed.

Lemma shrincs_stateless_resolve_forge hedged q_s q_h candidate :
  resolve (shrincs_R_stateless hedged q_s q_h)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate =
  terminal_measure (slh_message × slh_signature) slh_CHECK
    (shrincs_stateless_candidate_body candidate).
Proof.
by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE.
Qed.

Lemma shrincs_stateless_terminal hedged q_s q_h L c vc :
  terminal_adversary (slh_message × slh_signature) slh_CHECK
    (shrincs_forger false L c vc ∘ shrincs_R_stateless hedged q_s q_h)%sep.
Proof.
eapply terminal_adversary_link with
  (T := shrincs_message × shrincs_signature) (op := path_rom.FORGE)
  (d := shrincs_stateless_candidate_body).
- exists c.
  by rewrite /shrincs_forger path_rom.ps_forger_run.
- exact: shrincs_stateless_resolve_forge.
Qed.

Lemma shrincs_stateless_ideal_zero hedged q_s q_h L c vc :
  Pr' ((shrincs_forger false L c vc ∘ shrincs_R_stateless hedged q_s q_h) ∘
    slh_ideal_eucma_game hedged q_s false)%sep true = 0%R.
Proof.
eapply terminal_adversary_zero.
- exact: shrincs_stateless_terminal.
- move=> candidate h.
  rewrite slh_resolve_check.
  exact: slh_forge_false.
Qed.

Lemma shrincs_stateless_advantage_success hedged q_s q_h L c vc :
  AdvOf (slh_ideal_eucma_game hedged q_s)
    (shrincs_forger false L c vc ∘ shrincs_R_stateless hedged q_s q_h)%sep =
  Pr' ((shrincs_forger false L c vc ∘ shrincs_R_stateless hedged q_s q_h) ∘
    slh_ideal_eucma_game hedged q_s true)%sep true.
Proof.
by rewrite AdvE shrincs_stateless_ideal_zero subr0 ger0_norm.
Qed.
