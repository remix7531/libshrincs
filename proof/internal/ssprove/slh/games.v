(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.games

    The internal stateless EU-CMA endpoint samples independent secret elements
    on the finite virtual hypertree/FORS schedule. This is an eager semantic
    experiment; no eager/lazy equivalence is assumed. The concrete digest and
    typed model signer share those persistent keys. Every admitted attempt is
    charged and logged, including domain refusals. Only the terminal verdict
    depends on the experiment bit, after all aborting reads. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  games.stateful_rom.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import params model.address model.xmss
  model.fors model.hypertree model.signature bridge.model bridge.table.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

From Stdlib Require Import BinInt.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_message : choice_type := 'list ('word U8) × 'list ('word U8).
Definition slh_signature : choice_type := 'list ('word U8).
Definition slh_public_key : choice_type := bytes 16 × bytes 16.
Definition slh_randomizer_input : choice_type := kh_M shrincs_khf_prf_msg.

Definition slh_frame (cm : slh_message) : seq UInt8 :=
  int_to_bytes (uint U8 0) 1 ++ int_to_bytes (uint U8 (size cm.1)) 1
    ++ cm.1 ++ cm.2.

Definition slh_message_valid (cm : slh_message) : bool :=
  (size cm.1 <= 255) &&
  Z.leb (Z.of_nat (size (slh_frame cm))) (Z.sub (Z.pow 2 61) 81).

(** Every WOTS chain start and FORS leaf occurs once. These lists are symbolic:
    evaluating their closed sizes or enumerating them is unnecessary. *)
Definition slh_secret_schedule : seq shrincs_slh_secret_address :=
  flatten [seq flatten [seq flatten [seq
    [seq shrincs_slh_wots_prf_address (layer, tree, leaf) chain
      | chain <- iota 0 slh_chain_count]
    | leaf <- iota 0 (2 ^ slh_xmss_height)]
    | tree <- iota 0 (2 ^ (slh_xmss_height * (slh_layer_count - layer - 1)))]
    | layer <- iota 0 slh_layer_count] ++
  flatten [seq flatten [seq
    [seq shrincs_slh_fors_prf_address (0, tree, leaf) index
      | index <- iota 0 (slh_fors_count * 2 ^ slh_fors_height)]
    | leaf <- iota 0 (2 ^ slh_xmss_height)]
    | tree <- iota 0 (2 ^ (slh_xmss_height * (slh_layer_count - 1)))].

Fixpoint slh_sample_keys (addresses : seq shrincs_slh_secret_address) :
    raw_code shrincs_slh_secret_table :=
  if addresses is a :: rest then
    key ← dBytes 16 ;;
    keys ← slh_sample_keys rest ;;
    ret (setm keys a key)
  else ret emptym.

Lemma slh_sample_keys_valid (L : Locations) (I : Interface) addresses :
  ValidCode L I (slh_sample_keys addresses).
Proof.
elim: addresses => [|a rest ih].
- exact: valid_ret.
- eapply valid_bind; first exact: valid_scheme.
  move=> key.
  eapply valid_bind; first exact: ih.
  move=> keys; exact: valid_ret.
Qed.

#[export] Existing Instance slh_sample_keys_valid.

Definition slh_model_sign (keys : shrincs_slh_secret_table)
    (pk : slh_public_key) (cm : slh_message) (R : bytes 16) : slh_signature :=
  let: (md, tree, leaf) := slh_dsa_digest_message R pk.1 pk.2 (slh_frame cm) in
  let ti := Z.to_nat (wunsigned tree) in
  let li := Z.to_nat (wunsigned leaf) in
  let a := (0, ti, li) in
  let indices := shrincs_slh_sha256_fors_indices md in
  let fs := shrincs_slh_fors_sign shrincs_slh_table pk.1 keys a indices in
  let node := shrincs_slh_fors_recover shrincs_slh_table pk.1 a indices fs in
  let hs := shrincs_slh_hypertree_sign shrincs_slh_table pk.1 keys
    (ti * 2 ^ slh_xmss_height + li) node in
  R ++ shrincs_slh_encode_fors fs ++ shrincs_slh_encode_hypertree hs.

Definition slh_model_root pp keys : bytes 16 :=
  shrincs_slh_xmss_node shrincs_slh_table pp keys (4, 0, 0) slh_xmss_height 0.

Definition slh_GEN : nat := 3100.
Definition slh_SIGN : nat := 3101.
Definition slh_CHECK : nat := 3102.
Definition slh_state_loc := mkloc 3100
  (None : option (shrincs_slh_secret_table × slh_public_key)).
Definition slh_log_loc := mkloc 3101 ([::] : seq slh_message).
Definition slh_count_loc := mkloc 3102 (0 : nat).
Definition slh_done_loc := mkloc 3103 false.
Definition slh_randomizers_loc := mkloc 3104
  (emptym : chMap slh_randomizer_input (bytes 16)).
Definition slh_locations : Locations :=
  [fmap slh_state_loc; slh_log_loc; slh_count_loc; slh_done_loc;
    slh_randomizers_loc].

Definition slh_prefix := [interface
  [ slh_GEN ] : { 'unit ~> slh_public_key };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature }
].
Definition slh_interface := [interface
  [ slh_GEN ] : { 'unit ~> slh_public_key };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool }
].

Definition slh_gen_body : raw_code slh_public_key :=
  st ← get slh_state_loc ;;
  #assert ~~ isSome st ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  pp ← dBytes 16 ;;
  keys ← slh_sample_keys slh_secret_schedule ;;
  let pk := (pp, slh_model_root pp keys) in
  #put slh_state_loc := Some (keys, pk) ;;
  ret pk.

Definition slh_randomizer (input : slh_randomizer_input) : raw_code (bytes 16) :=
  table ← get slh_randomizers_loc ;;
  if getm table input is Some R then ret R else
    R ← dBytes 16 ;;
    #put slh_randomizers_loc := setm table input R ;;
    ret R.

Definition slh_sign_body (hedged : bool) (q_s : nat) (cm : slh_message) :
    raw_code ('option slh_signature) :=
  st ← getSome slh_state_loc ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  count ← get slh_count_loc ;;
  #assert (count < q_s) ;;
  #put slh_count_loc := count.+1 ;;
  log ← get slh_log_loc ;;
  #put slh_log_loc := cm :: log ;;
  if slh_message_valid cm then
    random ← (if hedged then (dBytes 16 : raw_code (bytes 16)) else ret st.2.1) ;;
    R ← slh_randomizer (false, random ++ slh_frame cm) ;;
    ret (Some (slh_model_sign st.1 st.2 cm R))
  else ret None.

Definition slh_check_body (candidate : slh_message × slh_signature) : raw_code 'bool :=
  st ← getSome slh_state_loc ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  log ← get slh_log_loc ;;
  #put slh_done_loc := true ;;
  ret (slh_message_valid candidate.1 && (candidate.1 \notin log) &&
    slh_dsa_verify candidate.1.2 candidate.2 candidate.1.1 st.2.1 st.2.2).

Definition slh_forge_body b candidate : raw_code 'bool :=
  accept ← slh_check_body candidate ;;
  ret (b && accept).

Definition slh_ideal_eucma_game (hedged : bool) (q_s : nat) (b : bool) :
    game slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_gen_body };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_sign_body hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_forge_body b c }
].
ssprove_valid.
all: unfold slh_gen_body, slh_sign_body, slh_forge_body, slh_check_body,
  slh_randomizer.
all: ssprove_valid.
exact: slh_sample_keys_valid.
Defined.

Definition slh_measure (c : raw_code (slh_message × slh_signature)) : raw_code 'bool :=
  candidate ← c ;;
  opr (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) candidate (fun b => ret b).

Lemma slh_prefix_sub : fsubmap slh_prefix slh_interface.
Proof.
apply fhas_fsubmap => kv hkv.
fmap_invert hkv; by fmap_solve.
Qed.

Definition slh_canonical_forger (LA : Locations)
    (c : raw_code (slh_message × slh_signature))
    (vc : ValidCode LA slh_prefix c) : package slh_interface A_export.
Proof.
notypeclasses refine [package LA;
  [ RUN.1 ] : { 'unit ~> 'bool } (_) { slh_measure c }
].
ssprove_valid.
unfold slh_measure.
eapply valid_bind.
- exact: valid_injectMap c slh_prefix_sub vc.
- move=> candidate.
  apply: valid_opr => [|v]; first by fmap_solve.
  exact: valid_ret.
Defined.

#[local] Open Scope ring_scope.

Lemma slh_forge_false candidate h :
  dfst (Pr_code (slh_forge_body false candidate) h) true = 0.
Proof.
unfold slh_forge_body.
apply: sf_bind_zero => verdict h'.
by rewrite dPr_ret dunit1E.
Qed.

Lemma slh_forger_run LA c vc :
  resolve (val (slh_canonical_forger LA c vc)) RUN tt = slh_measure c.
Proof. by rewrite /slh_canonical_forger /resolve /= coerce_kleisliE. Qed.

Lemma slh_resolve_check hedged q_s b candidate :
  resolve (val (slh_ideal_eucma_game hedged q_s b))
    (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) candidate =
  slh_forge_body b candidate.
Proof. by simplify_linking. Qed.

Lemma slh_measure_false hedged q_s c h :
  dfst (Pr_code (code_link (slh_measure c)
    (val (slh_ideal_eucma_game hedged q_s false))) h) true = 0.
Proof.
rewrite /slh_measure code_link_bind.
apply: sf_bind_zero => candidate h'.
cbn [code_link].
rewrite bind_ret slh_resolve_check.
exact: slh_forge_false.
Qed.

Lemma slh_measure_rename pi c :
  pi ∙ slh_measure c = slh_measure (pi ∙ c).
Proof. by rewrite /slh_measure mcode_bind. Qed.

Lemma slh_ideal_canonical_zero hedged q_s LA c vc :
  Pr' (slh_canonical_forger LA c vc ∘
    slh_ideal_eucma_game hedged q_s false)%sep true = 0.
Proof.
pose A := (slh_canonical_forger LA c vc : nom_package).
pose G := (slh_ideal_eucma_game hedged q_s false : nom_package).
pose pi := fresh G A.
have hd : disj (pi ∙ A) G by rewrite disjC; exact: fresh_disjoint.
change (Pr' (A ∘ G)%sep true = 0).
rewrite -{1}(@rename_alpha _ A pi).
rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link.
rewrite -rename_resolve /A slh_forger_run slh_measure_rename.
exact: slh_measure_false.
Qed.

Lemma slh_advantage_success hedged q_s LA c vc :
  AdvOf (slh_ideal_eucma_game hedged q_s) (slh_canonical_forger LA c vc) =
  Pr' (slh_canonical_forger LA c vc ∘
    slh_ideal_eucma_game hedged q_s true)%sep true.
Proof.
by rewrite AdvE (slh_ideal_canonical_zero hedged q_s LA c vc)
  subr0 ger0_norm.
Qed.
