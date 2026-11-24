(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateless

    The stateless router obtains the public seed and stateless root from the
    ideal-key SLH endpoint. It samples only stateful secrets locally and binds
    each forwarded message to the resulting stateful root. The shared local
    attempt counter and original-message log cover both signing paths. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules chain.ud games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import games instance scheme model.wire
  prf.inputs prf.schedule bridge.model bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.model
  prf.inputs prf.substitution prf.sampling prf.schedule router.split.
From Shrincs.internal.ssprove.slh Require Import games params model.address
  bridge.table.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt Lia.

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

Lemma shrincs_stateless_frame_bound (a b B : Z) :
  (a <= 255)%Z -> (b <= B - 384)%Z ->
  (2 + (a + (16 + b)) <= B - 81)%Z.
Proof.
lia.
Qed.

Lemma shrincs_stateless_message_valid sf_root cm :
  fxmss_sf_message_valid cm ->
  slh_message_valid (shrincs_fxmss_rom_embed_message sf_root cm).
Proof.
rewrite /fxmss_sf_message_valid /shrincs_sf_message_domain => /andP [hm hc].
rewrite /slh_message_valid shrincs_stateless_frame
  /shrincs_fxmss_rom_embed_message /= hc andTb.
move/leP: hc => hc.
move/Z.leb_le: hm => hm.
apply/Z.leb_le.
rewrite !size_cat size_tuple.
change (Z.le (Z.of_nat (2 + (size cm.1 + (16 + size cm.2))))
  (Z.sub (Z.pow 2 61) 81)).
rewrite !Znat.Nat2Z.inj_add.
apply: shrincs_stateless_frame_bound.
- exact: (proj1 (Znat.Nat2Z.inj_le (size cm.1) 255) hc).
- exact hm.
Qed.

Lemma shrincs_stateless_verify pk cm signature :
  shrincs_stateless_route signature ->
  shrincs_verify_finish pk cm signature None =
    fxmss_sf_message_valid cm &&
    slh_dsa_verify
      (shrincs_fxmss_rom_embed_message (slice pk 32 16) cm).2
      (behead signature)
      (shrincs_fxmss_rom_embed_message (slice pk 32 16) cm).1
      (slice pk 0 16) (slice pk 16 16).
Proof.
case: signature => [|indicator rest]; first by rewrite /shrincs_stateless_route.
rewrite /shrincs_stateless_route => hi.
rewrite /shrincs_verify_finish hi /shrincs_verify hi /fxmss_sf_message_valid
  /shrincs_fxmss_rom_embed_message.
by case: shrincs_sf_message_domain.
Qed.

Lemma shrincs_stateless_addresses_flat fors layer trees leaves n :
  shrincs_slh_prf_addresses fors layer trees leaves n =
    flatten [seq flatten [seq
      [seq (if fors then shrincs_slh_fors_prf_address
        else shrincs_slh_wots_prf_address) (layer, tree, leaf) j
        | j <- iota 0 n] | leaf <- iota 0 leaves] | tree <- iota 0 trees].
Proof.
rewrite /shrincs_slh_prf_addresses /shrincs_slh_prf_slots /allpairs
  map_flatten -map_comp.
congr (flatten _).
apply: eq_map => tree.
rewrite /= -map_comp map_flatten -map_comp.
congr (flatten _).
apply: eq_map => leaf.
by rewrite /= -map_comp.
Qed.

Lemma shrincs_stateless_schedule_flat (layers : seq nat)
    (trees : nat -> nat) leaves chains fors_layer fors_trees
    fors_leaves fors_secrets :
  flatten [seq flatten [seq flatten [seq
    [seq shrincs_slh_wots_prf_address (layer, tree, leaf) chain
      | chain <- iota 0 chains] | leaf <- iota 0 leaves]
    | tree <- iota 0 (trees layer)] | layer <- layers] ++
  flatten [seq flatten [seq
    [seq shrincs_slh_fors_prf_address (fors_layer, tree, leaf) index
      | index <- iota 0 fors_secrets] | leaf <- iota 0 fors_leaves]
    | tree <- iota 0 fors_trees] =
  shrincs_slh_table_addresses [seq (layer, trees layer) | layer <- layers]
    leaves chains fors_layer fors_trees fors_leaves fors_secrets.
Proof.
rewrite /shrincs_slh_table_addresses -map_comp.
rewrite -(@shrincs_stateless_addresses_flat true fors_layer).
congr (_ ++ _).
congr (flatten _).
apply: eq_map => layer.
exact: esym (shrincs_stateless_addresses_flat false layer (trees layer) leaves chains).
Qed.

Lemma shrincs_stateless_layers (power : nat -> nat) :
  [seq (layer, power (9 * (5 - layer - 1))) | layer <- iota 0 5] =
  [:: (0, power 36); (1, power 27); (2, power 18);
    (3, power 9); (4, power 0)].
Proof.
reflexivity.
Qed.

Lemma shrincs_stateless_schedule_power (power : nat -> nat) :
  flatten [seq flatten [seq flatten [seq
    [seq shrincs_slh_wots_prf_address (layer, tree, leaf) chain
      | chain <- iota 0 slh_chain_count]
    | leaf <- iota 0 (power slh_xmss_height)]
    | tree <- iota 0 (power (slh_xmss_height * (slh_layer_count - layer - 1)))]
    | layer <- iota 0 slh_layer_count] ++
  flatten [seq flatten [seq
    [seq shrincs_slh_fors_prf_address (0, tree, leaf) index
      | index <- iota 0 (slh_fors_count * power slh_fors_height)]
    | leaf <- iota 0 (power slh_xmss_height)]
    | tree <- iota 0 (power (slh_xmss_height * (slh_layer_count - 1)))] =
  shrincs_slh_table_addresses
    [:: (0, power 36); (1, power 27); (2, power 18);
      (3, power 9); (4, power 0)]
    (power 9) 35 0 (power 36) (power 9) (10 * power 13).
Proof.
rewrite shrincs_stateless_schedule_flat.
rewrite /slh_xmss_height /slh_layer_count /slh_chain_count
  /slh_fors_count /slh_fors_height.
rewrite shrincs_stateless_layers.
reflexivity.
Qed.

Lemma shrincs_stateless_schedule :
  slh_secret_schedule = shrincs_slh_secret_schedule.
Proof.
exact (shrincs_stateless_schedule_power (expn 2)).
Qed.

Lemma shrincs_stateless_reindex_congr pp addresses tab tab' :
  (forall a, a \in addresses ->
    getm tab (shrincs_slh_prf_address_input pp a) =
    getm tab' (shrincs_slh_prf_address_input pp a)) ->
  shrincs_slh_reindex_table pp tab addresses =
    shrincs_slh_reindex_table pp tab' addresses.
Proof.
elim: addresses => [|a rest ih] h; first reflexivity.
rewrite /shrincs_slh_reindex_table -/shrincs_slh_reindex_table (h a (mem_head a rest)).
congr (setm _ a _).
apply: ih => x hx.
apply: h.
by rewrite in_cons hx orbT.
Qed.

Lemma shrincs_stateless_reindex_set_absent pp addresses tab input key :
  input \notin [seq shrincs_slh_prf_address_input pp a | a <- addresses] ->
  shrincs_slh_reindex_table pp (setm tab input key) addresses =
    shrincs_slh_reindex_table pp tab addresses.
Proof.
move=> hn.
apply: shrincs_stateless_reindex_congr => a ha.
rewrite setmE.
case: eqP => [he|hne]; last reflexivity.
exfalso.
apply: (negP hn).
rewrite -he.
exact: map_f ha.
Qed.

Lemma shrincs_stateless_reindex_cons pp a addresses tab key :
  shrincs_slh_prf_address_input pp a \notin
    [seq shrincs_slh_prf_address_input pp x | x <- addresses] ->
  shrincs_slh_reindex_table pp
    (setm tab (shrincs_slh_prf_address_input pp a) key) (a :: addresses) =
  setm (shrincs_slh_reindex_table pp tab addresses) a key.
Proof.
move=> hn.
rewrite /shrincs_slh_reindex_table -/shrincs_slh_reindex_table setmE eqxx.
by rewrite (shrincs_stateless_reindex_set_absent pp addresses tab _ key hn).
Qed.

Lemma shrincs_stateless_sample_cons m ms :
  shrincs_prf_sample_table (m :: ms) =
    (key ← dBytes 16 ;;
     tab ← shrincs_prf_sample_table ms ;;
     ret (setm tab m key)).
Proof.
rewrite /shrincs_prf_sample_table.
change (dBytes 16) with (kh_dN shrincs_khf_prf).
generalize (kh_dN shrincs_khf_prf) => d.
cbn [size sample_seq].
rewrite !bind_assoc.
congr (bind _ _).
apply boolp.funext => key.
rewrite !bind_assoc.
congr (bind _ _).
Qed.

Lemma shrincs_stateless_sample_reindex pp addresses :
  uniq [seq shrincs_slh_prf_address_input pp a | a <- addresses] ->
  (tab ← shrincs_prf_sample_table
    [seq shrincs_slh_prf_address_input pp a | a <- addresses] ;;
   ret (shrincs_slh_reindex_table pp tab addresses)) =
  slh_sample_keys addresses.
Proof.
elim: addresses => [|a rest ih].
- reflexivity.
- move=> /andP [hn hu].
  rewrite /map -/map shrincs_stateless_sample_cons
    /slh_sample_keys -/slh_sample_keys.
  generalize (dBytes 16) => d.
  rewrite !bind_assoc.
  congr (bind _ _).
  apply boolp.funext => key.
  rewrite -(ih hu) !bind_assoc.
  congr (bind _ _).
  apply boolp.funext => tab.
  cbn [bind].
  by rewrite shrincs_stateless_reindex_cons.
Qed.

Lemma shrincs_stateless_inputs_five pp b d as_
    t0 t1 t2 t3 t4 leaves chains fors_trees fors_leaves fors_secrets :
  shrincs_prf_queries pp b d as_
    [:: (uint U8 0, t0); (uint U8 1, t1); (uint U8 2, t2);
      (uint U8 3, t3); (uint U8 4, t4)] leaves chains
    (uint U8 0) fors_trees fors_leaves fors_secrets =
  shrincs_fxmss_prf_queries pp b d as_ ++
    [seq shrincs_slh_prf_address_input pp a |
      a <- shrincs_slh_table_addresses
        [:: (0,t0); (1,t1); (2,t2); (3,t3); (4,t4)]
        leaves chains 0 fors_trees fors_leaves fors_secrets].
Proof.
rewrite /shrincs_prf_queries shrincs_slh_table_addresses_inputs.
reflexivity.
Qed.

Lemma shrincs_stateless_inputs pp b d :
  shrincs_prf_schedule pp b d =
  shrincs_fxmss_prf_queries pp b (uint U8 d) (shrincs_fxmss_schedule (b, d)) ++
    [seq shrincs_slh_prf_address_input pp a | a <- shrincs_slh_secret_schedule].
Proof.
exact (@shrincs_stateless_inputs_five pp b (uint U8 d)
  (shrincs_fxmss_schedule (b,d)) (2 ^ 36) (2 ^ 27) (2 ^ 18)
  (2 ^ 9) (2 ^ 0) (2 ^ 9) 35 (2 ^ 36) (2 ^ 9) (10 * 2 ^ 13)).
Qed.

Lemma shrincs_stateless_sample_reindex_split pp ms addresses target inputs :
  target = addresses ->
  inputs = ms ++ [seq shrincs_slh_prf_address_input pp a | a <- addresses] ->
  uniq inputs ->
  (tab ← shrincs_prf_sample_table
    [seq shrincs_slh_prf_address_input pp a | a <- addresses] ;;
   ret (shrincs_slh_reindex_table pp tab addresses)) =
  slh_sample_keys target.
Proof.
move=> -> ->.
rewrite cat_uniq => /and3P [_ _ hu].
exact: shrincs_stateless_sample_reindex hu.
Qed.

Lemma shrincs_stateless_sample_schedule pp :
  (tab ← shrincs_prf_sample_table
    [seq shrincs_slh_prf_address_input pp a | a <- shrincs_slh_secret_schedule] ;;
   ret (shrincs_prf_stateless_keys pp tab)) =
  slh_sample_keys slh_secret_schedule.
Proof.
exact (@shrincs_stateless_sample_reindex_split pp
  (shrincs_fxmss_prf_queries pp false (uint U8 0) (shrincs_fxmss_schedule (false,0)))
  shrincs_slh_secret_schedule slh_secret_schedule (shrincs_prf_schedule pp false 0)
  shrincs_stateless_schedule (shrincs_stateless_inputs pp false 0)
  (shrincs_prf_schedule_uniq pp false 0)).
Qed.

Lemma shrincs_stateless_uniform_keys_split pp sp :
  shrincs_prf_uniform_keys pp sp =
  (sf ← shrincs_prf_sample_table
    (shrincs_fxmss_prf_queries pp sp.1 (uint U8 sp.2) (shrincs_fxmss_schedule sp)) ;;
   sl ← shrincs_prf_sample_table
    [seq shrincs_slh_prf_address_input pp a | a <- shrincs_slh_secret_schedule] ;;
   ret (unionm sf sl)).
Proof.
case: sp => b d.
exact (eq_trans (congr1 shrincs_prf_sample_table (shrincs_stateless_inputs pp b d))
  (@shrincs_prf_sample_table_cat
    (shrincs_fxmss_prf_queries pp b (uint U8 d) (shrincs_fxmss_schedule (b,d)))
    [seq shrincs_slh_prf_address_input pp a | a <- shrincs_slh_secret_schedule])).
Qed.

Lemma shrincs_stateless_table_absent ms keys input :
  input \notin ms -> getm (shrincs_prf_table ms keys) input = None.
Proof.
elim: ms keys => [|m rest ih] [|key keys];
  try by rewrite /shrincs_prf_table emptymE.
rewrite in_cons negb_or => /andP [hn hr].
rewrite /shrincs_prf_table -/shrincs_prf_table setmE (negbTE hn).
exact: ih hr.
Qed.

Lemma shrincs_stateless_sf_input_ne pp pp' b d a j addr :
  shrincs_fxmss_prf_input pp a b d j != shrincs_slh_prf_address_input pp' addr.
Proof.
case: addr => [[[[[layer tree] tag] leaf] x] y].
rewrite /shrincs_slh_prf_address_input.
case: ifP => ht; apply/eqP.
- exact: shrincs_prf_sf_wots_disjoint.
- exact: shrincs_prf_sf_fors_disjoint.
Qed.

Lemma shrincs_stateless_sl_table_sf_absent pp pp' b d a j addresses keys :
  getm (shrincs_prf_table
    [seq shrincs_slh_prf_address_input pp' addr | addr <- addresses] keys)
    (shrincs_fxmss_prf_input pp a b d j) = None.
Proof.
apply: shrincs_stateless_table_absent.
apply/negP => /mapP [addr ha he].
apply: (negP (shrincs_stateless_sf_input_ne pp pp' b d a j addr)).
exact/eqP.
Qed.

Lemma shrincs_stateless_sf_table_sl_absent pp pp' b d addresses keys addr :
  getm (shrincs_prf_table (shrincs_fxmss_prf_queries pp b d addresses) keys)
    (shrincs_slh_prf_address_input pp' addr) = None.
Proof.
apply: shrincs_stateless_table_absent.
apply/negP => /allpairsP [[a j] [ha hj he]].
apply: (negP (shrincs_stateless_sf_input_ne pp pp' b d a j addr)).
apply/eqP.
exact: esym he.
Qed.

Lemma shrincs_stateless_stateful_keys_union pp pp' b d sf addresses keys :
  shrincs_prf_stateful_keys pp b d
    (unionm sf (shrincs_prf_table
      [seq shrincs_slh_prf_address_input pp' addr | addr <- addresses] keys)) =
  shrincs_prf_stateful_keys pp b d sf.
Proof.
apply boolp.funext => a.
rewrite /shrincs_prf_stateful_keys.
apply: eq_map => j.
rewrite /shrincs_prf_lookup unionmE shrincs_stateless_sl_table_sf_absent.
by case: (getm sf (shrincs_fxmss_prf_input pp a b d j)).
Qed.

Lemma shrincs_stateless_reindex_union pp pp' b d addresses keys sl target :
  shrincs_slh_reindex_table pp'
    (unionm (shrincs_prf_table (shrincs_fxmss_prf_queries pp b d addresses) keys) sl)
    target =
  shrincs_slh_reindex_table pp' sl target.
Proof.
apply: shrincs_stateless_reindex_congr => addr ha.
by rewrite unionmE shrincs_stateless_sf_table_sl_absent.
Qed.

Definition shrincs_stateless_randomizers_rel
    (shared sf sl : chMap (kh_M shrincs_khf_prf_msg) (bytes 16)) : Prop :=
  forall input, getm shared input =
    if input.1 then getm sf input else getm sl input.

Lemma shrincs_stateless_randomizers_empty :
  shrincs_stateless_randomizers_rel emptym emptym emptym.
Proof.
move=> [path payload].
rewrite !emptymE.
by case: path.
Qed.

Lemma shrincs_stateless_randomizers_set_sf shared sf sl payload key :
  shrincs_stateless_randomizers_rel shared sf sl ->
  shrincs_stateless_randomizers_rel (setm shared (true,payload) key)
    (setm sf (true,payload) key) sl.
Proof.
move=> h [path input].
case: path; by rewrite !setmE /= h.
Qed.

Lemma shrincs_stateless_randomizers_set_sl shared sf sl payload key :
  shrincs_stateless_randomizers_rel shared sf sl ->
  shrincs_stateless_randomizers_rel (setm shared (false,payload) key)
    sf (setm sl (false,payload) key).
Proof.
move=> h [path input].
case: path; by rewrite !setmE /= h.
Qed.

Definition shrincs_stateless_state_rel
    (full local : option shrincs_prf_state)
    (component : option (shrincs_slh_secret_table × slh_public_key)) : Prop :=
  match full, local, component with
  | None, None, None => True
  | Some s0, Some s1, Some (keys,pk) =>
      [/\ s0.2.2 = s1.2.2,
          pk = (slice s0.2.2.1 0 16, slice s0.2.2.1 16 16),
          keys = shrincs_prf_stateless_keys (slice s0.2.2.1 0 16) s0.1 &
          shrincs_prf_stateful_keys (slice s0.2.2.1 0 16)
            s0.2.2.2.1.1 (uint U8 s0.2.2.2.1.2) s0.1 =
          shrincs_prf_stateful_keys (slice s0.2.2.1 0 16)
            s0.2.2.2.1.1 (uint U8 s0.2.2.2.1.2) s1.1]
  | _, _, _ => False
  end.

Definition shrincs_stateless_log_rel (st : option shrincs_prf_state)
    (full : seq shrincs_message) (forwarded : seq slh_message) : Prop :=
  match st with
  | None => full = [::] /\ forwarded = [::]
  | Some s => {subset forwarded <=
      [seq shrincs_fxmss_rom_embed_message (slice s.2.2.1 32 16) cm | cm <- full]}
  end.

Definition shrincs_stateless_private : Locations :=
  [fmap shrincs_prf_st_loc; shrincs_prf_randomizers_loc;
    slh_state_loc; slh_randomizers_loc; slh_log_loc; slh_count_loc; slh_done_loc].

Definition shrincs_stateless_core_inv q_s slack : precond :=
  heap_ignore shrincs_stateless_private ⋊
  rel_app [:: (lhs, shrincs_prf_st_loc); (rhs, shrincs_prf_st_loc);
    (rhs, slh_state_loc)] shrincs_stateless_state_rel ⋊
  rel_app [:: (lhs, shrincs_prf_randomizers_loc);
    (rhs, shrincs_prf_randomizers_loc); (rhs, slh_randomizers_loc)]
    shrincs_stateless_randomizers_rel ⋊
  rel_app [:: (lhs, shrincs_prf_st_loc); (lhs, shrincs_prf_log_loc);
    (rhs, slh_log_loc)] shrincs_stateless_log_rel ⋊
  rel_app [:: (lhs, path_rom.ps_scnt_loc); (rhs, slh_count_loc)]
    (fun full component => component + slack <= full /\ full <= q_s).

Definition shrincs_stateless_inv q_s slack : precond :=
  shrincs_stateless_core_inv q_s slack ⋊
  rel_app [:: (lhs, path_rom.ps_done_loc); (rhs, slh_done_loc)] eq.

Lemma shrincs_stateless_inv_invariant q_s :
  Invariant shrincs_prf_locations (unionm shrincs_prf_locations slh_locations)
    (shrincs_stateless_inv q_s 0).
Proof.
rewrite /shrincs_stateless_inv /shrincs_stateless_core_inv.
ssprove_invariant.
- by rewrite /rel_empty /shrincs_stateless_state_rel.
- exact: shrincs_stateless_randomizers_empty.
- by split.
- split; [reflexivity | exact: leq0n].
- reflexivity.
Qed.

Lemma shrincs_stateless_core_inv_put q_s slack (l : Location) (v : l) :
  l.1 \notin [:: shrincs_prf_st_loc.1; shrincs_prf_randomizers_loc.1;
    slh_state_loc.1; slh_randomizers_loc.1; shrincs_prf_log_loc.1;
    slh_log_loc.1; path_rom.ps_scnt_loc.1; slh_count_loc.1] ->
  put_pre_cond l v (shrincs_stateless_core_inv q_s slack).
Proof.
rewrite !in_cons !negb_or andbT =>
  /andP [hst /andP [hr /andP [hss /andP [hsr /andP [hl /andP [hsl /andP [hc hsc]]]]]]].
rewrite /shrincs_stateless_core_inv.
repeat apply: put_pre_cond_conj.
- exact: put_pre_cond_heap_ignore.
- apply: put_pre_cond_rel_app.
  by rewrite /= !in_cons !negb_or !andbT hst hss.
- apply: put_pre_cond_rel_app.
  by rewrite /= !in_cons !negb_or !andbT hr hsr.
- apply: put_pre_cond_rel_app.
  by rewrite /= !in_cons !negb_or !andbT hst hl hsl.
- change (put_pre_cond l v
    (rel_app [:: (lhs,path_rom.ps_scnt_loc); (rhs,slh_count_loc)]
      (fun full component => component + slack <= full))).
  apply: put_pre_cond_rel_app.
  by rewrite /= !in_cons !negb_or !andbT hc hsc.
- change (put_pre_cond l v
    (rel_app [:: (lhs,path_rom.ps_scnt_loc)] (fun full => full <= q_s))).
  apply: put_pre_cond_rel_app.
  by rewrite /= !in_cons !negb_or !andbT hc.
Qed.

Lemma shrincs_stateless_state_gen pp b d sf_addresses sl_addresses sf_keys sl_keys
    (sl_root sf_root : bytes 16) :
  let sf := shrincs_prf_table
    (shrincs_fxmss_prf_queries pp b (uint U8 d) sf_addresses) sf_keys in
  let sl := shrincs_prf_table
    [seq shrincs_slh_prf_address_input pp a | a <- sl_addresses] sl_keys in
  let pk : bytes 48 := [tuple of pp ++ sl_root ++ sf_root] in
  shrincs_stateless_state_rel
    (Some (unionm sf sl, (zeros 16, (pk, ((b,d),0)))))
    (Some (sf, (zeros 16, (pk, ((b,d),0)))))
    (Some (shrincs_prf_stateless_keys pp sl, (pp,sl_root))).
Proof.
have [hpp hsl hsf] := shrincs_fxmss_rom_public_key_slices pp sl_root sf_root.
cbv beta iota zeta delta [shrincs_stateless_state_rel fst snd].
rewrite hpp hsl.
split.
- reflexivity.
- reflexivity.
- exact (esym (@shrincs_stateless_reindex_union pp pp b (uint U8 d)
    sf_addresses sf_keys
    (shrincs_prf_table [seq shrincs_slh_prf_address_input pp a | a <- sl_addresses] sl_keys)
    shrincs_slh_secret_schedule)).
- exact (@shrincs_stateless_stateful_keys_union pp pp b (uint U8 d)
    (shrincs_prf_table (shrincs_fxmss_prf_queries pp b (uint U8 d) sf_addresses) sf_keys)
    sl_addresses sl_keys).
Qed.

Lemma shrincs_stateless_inv_gen q_s slack s0 s1 full local component :
  shrincs_stateless_inv q_s slack (s0,s1) ->
  get_heap s0 shrincs_prf_st_loc = None ->
  shrincs_stateless_state_rel (Some full) (Some local) (Some component) ->
  shrincs_stateless_inv q_s slack
    (set_heap s0 shrincs_prf_st_loc (Some full),
     set_heap (set_heap s1 slh_state_loc (Some component))
       shrincs_prf_st_loc (Some local)).
Proof.
move=> [[[[[hi hs] hr] hl] hc] hd] hnone hnew.
cbv beta iota delta [rel_app get_side fst snd] in hr, hl, hc, hd.
rewrite hnone /shrincs_stateless_log_rel in hl.
case: hl => hlog hforwarded.
have hi' : heap_ignore shrincs_stateless_private
  (set_heap s0 shrincs_prf_st_loc (Some full),
   set_heap (set_heap s1 slh_state_loc (Some component))
     shrincs_prf_st_loc (Some local)).
{
  apply: heap_ignore_set_l;
    first by rewrite /shrincs_stateless_private !domm_set !in_fset1U /=.
  apply: heap_ignore_set_r;
    first by rewrite /shrincs_stateless_private !domm_set !in_fset1U /=.
  apply: heap_ignore_set_r;
    first by rewrite /shrincs_stateless_private !domm_set !in_fset1U /=.
  exact hi.
}
cbv beta iota delta [shrincs_stateless_inv shrincs_stateless_core_inv
  rel_app get_side fst snd inv_conj].
repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first reflexivity].
have hl' : shrincs_stateless_log_rel (Some full)
  (get_heap s0 shrincs_prf_log_loc) (get_heap s1 slh_log_loc).
{
  rewrite hlog hforwarded /shrincs_stateless_log_rel.
  by move=> cm; rewrite in_nil.
}
exact (conj (conj (conj (conj (conj hi' hnew) hr) hl') hc) hd).
Qed.

Lemma shrincs_stateless_public_key_union pp b d sf_addresses sl_addresses sf_keys sl_keys :
  let sf := shrincs_prf_table
    (shrincs_fxmss_prf_queries pp b (uint U8 d) sf_addresses) sf_keys in
  let sl := shrincs_prf_table
    [seq shrincs_slh_prf_address_input pp a | a <- sl_addresses] sl_keys in
  shrincs_prf_public_key pp b d (unionm sf sl) =
  match shrincs_fxmss_node shrincs_fxmss_sha256
    (shrincs_prf_stateful_keys pp b (uint U8 d) sf)
    (uint U64 0) (uint U8 255) pp b (uint U8 d) with
  | Some sf_root => Some [tuple of pp ++
      slh_model_root pp (shrincs_prf_stateless_keys pp sl) ++ sf_root]
  | None => None
  end.
Proof.
move=> sf sl.
rewrite /shrincs_prf_public_key /slh_model_root.
rewrite (@shrincs_stateless_stateful_keys_union pp pp b (uint U8 d)
  sf sl_addresses sl_keys).
have hsl : shrincs_prf_stateless_keys pp (unionm sf sl) =
    shrincs_prf_stateless_keys pp sl :=
  @shrincs_stateless_reindex_union pp pp b (uint U8 d) sf_addresses sf_keys
    sl shrincs_slh_secret_schedule.
rewrite hsl.
reflexivity.
Qed.
