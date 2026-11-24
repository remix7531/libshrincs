(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.keys_simulation

    The secret-key backend is used only during generation. Before generation
    its table is empty; afterwards all operations use the shared derived table. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo
  games.prf_memo_state games.prf_memo_coupling toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment
  prf.reduction prf.initialization.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_prf_keys_private : Locations :=
  [fmap prf_memo_tab_loc shrincs_khf_prf; prf_memo_cnt_loc;
    prf.prf_k_loc shrincs_khf_prf; prf.prf_qs_loc shrincs_khf_prf].

Definition shrincs_prf_keys_rel (st : option shrincs_prf_state)
    (tab : chMap (kh_M shrincs_khf_prf) (bytes 16))
    (qs : seq (kh_M shrincs_khf_prf)) (cnt : nat)
    (key : option (bytes 16)) : Prop :=
  st = None -> [/\ tab = emptym, qs = [::], cnt = 0 & key = None].

Definition shrincs_prf_keys_inv : precond :=
  heap_ignore shrincs_prf_keys_private ⋊ rel_app
    [:: (lhs, shrincs_prf_st_loc); (rhs, prf_memo_tab_loc shrincs_khf_prf);
        (rhs, prf.prf_qs_loc shrincs_khf_prf); (rhs, prf_memo_cnt_loc);
        (rhs, prf.prf_k_loc shrincs_khf_prf)] shrincs_prf_keys_rel.

Lemma shrincs_prf_keys_inv_put (l : Location) (v : l) :
  l.1 \notin [:: shrincs_prf_st_loc.1; (prf_memo_tab_loc shrincs_khf_prf).1;
    (prf.prf_qs_loc shrincs_khf_prf).1; prf_memo_cnt_loc.1;
    (prf.prf_k_loc shrincs_khf_prf).1] ->
  put_pre_cond l v shrincs_prf_keys_inv.
Proof.
move=> hl.
rewrite /shrincs_prf_keys_inv.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
apply: put_pre_cond_rel_app.
by move: hl; rewrite /= !in_cons !orbF.
Qed.

(* Preserve typed heap projections while simplifying the relational predicates. *)
Local Opaque get_heap set_heap.

Lemma shrincs_prf_keys_inv_gen st s0 s1 :
  heap_ignore shrincs_prf_keys_private (s0,s1) ->
  shrincs_prf_keys_inv
    (set_heap s0 shrincs_prf_st_loc (Some st),
     set_heap s1 shrincs_prf_st_loc (Some st)).
Proof.
move=> hi; split; first exact: put_pre_cond_heap_ignore hi.
cbv beta iota delta [rel_app get_side fst snd].
rewrite -> (get_set_heap_eq s0 shrincs_prf_st_loc (Some st)).
by rewrite /shrincs_prf_keys_rel.
Qed.

Lemma shrincs_prf_keys_inv_empty s0 s1 :
  shrincs_prf_keys_inv (s0,s1) -> get_heap s0 shrincs_prf_st_loc = None ->
  prf_memo_rel shrincs_khf_prf shrincs_prf_keys_private [::] 0 (s0,s1) /\
    get_heap s1 (prf.prf_k_loc shrincs_khf_prf) = None.
Proof.
move=> [hi hr] hs.
cbv beta iota delta [rel_app get_side fst snd] in hr.
have [ht hq hc hk] := hr hs.
split; last exact: hk.
split; first exact: hi.
cbv beta iota delta [rel_app get_side fst snd].
rewrite ht hq hc. split=> //.
Qed.

Lemma r_shrincs_prf_keys_table bit pp sp :
  shrincs_setup_valid sp ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_keys_inv (s0,s1) /\
      get_heap s0 shrincs_prf_st_loc = None ⦄
    (if bit then shrincs_prf_keyed_keys pp sp else shrincs_prf_uniform_keys pp sp)
    ≈ code_link (code_link (shrincs_prf_oracle_keys pp sp)
        (R_prf_memo shrincs_khf_prf schedule.shrincs_prf_budget))
        (prf.PRF_game shrincs_khf_prf schedule.shrincs_prf_budget bit)
    ⦃ fun '(t0,s0) '(t1,s1) => t0=t1 /\
      heap_ignore shrincs_prf_keys_private (s0,s1) ⦄.
Proof.
move=> hv.
have hl : shape.shrincs_fxmss_structure_legal sp.1 sp.2 by exact: hv.
case: bit.
- eapply rpre_weaken_rule with (pre := fun '(s0,s1) =>
    prf_memo_rel shrincs_khf_prf shrincs_prf_keys_private [::] 0 (s0,s1) /\
    get_heap s1 (prf.prf_k_loc shrincs_khf_prf) = None); last first.
  { move=> s0 s1 [hi hs]. exact: shrincs_prf_keys_inv_empty hi hs. }
  eapply rpost_weaken_rule.
  + apply: r_shrincs_prf_sampled_key_schedule hl;
      by rewrite /shrincs_prf_keys_private !domm_set !in_fset1U /=.
  + move=> [t0 s0] [t1 s1] [he [k [hi hr]]].
    split; first exact: he. exact: (proj1 hi).
- eapply rpre_weaken_rule with (pre := fun '(s0,s1) =>
    prf_memo_rel shrincs_khf_prf shrincs_prf_keys_private [::] 0 (s0,s1)); last first.
  { move=> s0 s1 [hi hs].
    have [h _] := shrincs_prf_keys_inv_empty s0 s1 hi hs. exact: h. }
  eapply rpost_weaken_rule.
  + apply: sampling.r_shrincs_prf_ideal_schedule hl;
      by rewrite /shrincs_prf_keys_private !domm_set !in_fset1U /=.
  + by move=> [t0 s0] [t1 s1] [he [hi hr]]; split.
Qed.

Lemma r_shrincs_prf_keys_gen
    (keys0 keys1 : bytes 16 -> shrincs_setup -> raw_code shrincs_prf_key_table)
    (p0 p1 : raw_package)
    (hkeys : forall pp sp, shrincs_setup_valid sp ->
      ⊢ ⦃ fun '(s0,s1) => shrincs_prf_keys_inv (s0,s1) /\
          get_heap s0 shrincs_prf_st_loc = None ⦄
        keys0 pp sp ≈ code_link (code_link (keys1 pp sp) p0) p1
        ⦃ fun '(t0,s0) '(t1,s1) => t0=t1 /\
          heap_ignore shrincs_prf_keys_private (s0,s1) ⦄) sp :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_keys_inv (s0,s1) ⦄
    shrincs_prf_gen_body keys0 (dBytes 16) sp
    ≈ code_link (code_link (shrincs_prf_gen_body keys1 (dBytes 16) sp) p0) p1
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_keys_inv (s0,s1) ⦄.
Proof.
rewrite /shrincs_prf_gen_body.
cbn [code_link bind]. fold @code_link.
rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hv _.
eapply (@r_get_remember_lhs _ _ shrincs_prf_st_loc _ _ shrincs_prf_keys_inv _) => sto.
eapply (r_get_rhs_known shrincs_prf_st_loc sto).
{ move=> s0 s1 [[hi hr] hs].
  have he := hi shrincs_prf_st_loc (ltac:(fmap_solve)).
  change (get_heap s0 shrincs_prf_st_loc = sto) in hs. by rewrite -he hs. }
fold @code_link. rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hsto _.
case: sto hsto => [st|] hsto; first discriminate.
eapply r_get_remember_lhs => done.
eapply (r_get_rhs_known path_rom.ps_done_loc done).
{ move=> s0 s1 [[[hi hr] hs] hd].
  have he := hi path_rom.ps_done_loc (ltac:(fmap_solve)).
  change (get_heap s0 path_rom.ps_done_loc = done) in hd. by rewrite -he hd. }
fold @code_link. rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hd _.
eapply rpre_weaken_rule with (pre := fun '(s0,s1) =>
  shrincs_prf_keys_inv (s0,s1) /\ get_heap s0 shrincs_prf_st_loc = None);
  last by move=> s0 s1 [[hi hs] _]; split.
rewrite (code_link_bind (dBytes 16))
  (code_link_scheme _ _ _ _ (prog_valid (dBytes 16)))
  (code_link_bind (dBytes 16))
  (code_link_scheme _ _ _ _ (prog_valid (dBytes 16))).
eapply r_scheme_bind; first exact: prog_valid.
move=> pp.
rewrite !code_link_bind.
eapply r_bind with (mid := fun '(t0,s0) '(t1,s1) => t0=t1 /\
  heap_ignore shrincs_prf_keys_private (s0,s1)).
- exact: hkeys hv.
- move=> t0 t1.
  apply rpre_hypothesis_rule => s0 s1 [he hi]. subst t1.
  eapply rpre_weaken_rule with (pre := fun '(s0,s1) => heap_ignore shrincs_prf_keys_private (s0,s1));
    last by move=> u0 u1 [/= -> ->].
  rewrite (code_link_bind (dBytes 16))
    (code_link_scheme _ _ _ _ (prog_valid (dBytes 16)))
    (code_link_bind (dBytes 16))
    (code_link_scheme _ _ _ _ (prog_valid (dBytes 16))).
  eapply r_scheme_bind; first exact: prog_valid.
  move=> kp.
  case hp: (model.shrincs_prf_public_key pp sp.1 sp.2 t0) => [pk|].
  + cbn [code_link]. apply r_put_lhs. apply r_put_rhs. apply r_ret.
    move=> u0 u1 [v [[w [h ->]] ->]]. split; first reflexivity.
    exact: shrincs_prf_keys_inv_gen h.
  + cbn [code_link]. apply r_fail.
Qed.

Definition shrincs_prf_keys_common_locations : Locations :=
  [fmap path_rom.ps_done_loc; path_rom.ps_scnt_loc; path_rom.ps_hcnt_loc;
    shrincs_prf_log_loc; shrincs_prf_rom_loc].

Lemma r_shrincs_prf_keys_common {T : choiceType} (c : raw_code T) p0 p1 :
  ValidCode shrincs_prf_keys_common_locations [interface] c ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_keys_inv (s0,s1) ⦄
    c ≈ code_link (code_link c p0) p1
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_keys_inv (s0,s1) ⦄.
Proof.
move=> vc.
rewrite !(code_link_scheme _ _ _ _ vc).
apply: (r_reflexivity_alt shrincs_prf_keys_inv _ vc).
- move=> l hl s0 s1 [hi hr]. apply: hi. by fmap_invert hl; fmap_solve.
- move=> l v hl. apply: shrincs_prf_keys_inv_put. by fmap_invert hl.
Qed.

Lemma r_shrincs_prf_keys_sign hedged q_s request p0 p1 :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_keys_inv (s0,s1) ⦄
    shrincs_prf_sign_body shrincs_prf_keyed_randomizer hedged q_s request
    ≈ code_link (code_link
        (shrincs_prf_sign_body shrincs_prf_keyed_randomizer hedged q_s request) p0) p1
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_keys_inv (s0,s1) ⦄.
Proof.
rewrite /shrincs_prf_sign_body.
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get shrincs_prf_st_loc));
  first apply cmd_get_preserve_pre.
{ move=> s0 s1 [hi hr]. exact: hi shrincs_prf_st_loc (ltac:(fmap_solve)). }
move=> sto.
fold @code_link. rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hsto hsto'.
case: sto hsto hsto' => [st|] hsto hsto'; last discriminate.
cbn [code_link bind getSome].
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get path_rom.ps_done_loc));
  first apply cmd_get_preserve_pre.
{ move=> s0 s1 [hi hr]. exact: hi path_rom.ps_done_loc (ltac:(fmap_solve)). }
move=> done.
fold @code_link. rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hd _.
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get path_rom.ps_scnt_loc));
  first apply cmd_get_preserve_pre.
{ move=> s0 s1 [hi hr]. exact: hi path_rom.ps_scnt_loc (ltac:(fmap_solve)). }
move=> count.
fold @code_link. rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hb _.
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _)
  (cmd_put path_rom.ps_scnt_loc count.+1)); first apply cmd_put_preserve_pre.
{ apply: shrincs_prf_keys_inv_put. by []. }
move=> [].
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get shrincs_prf_log_loc));
  first apply cmd_get_preserve_pre.
{ move=> s0 s1 [hi hr]. exact: hi shrincs_prf_log_loc (ltac:(fmap_solve)). }
move=> log.
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _)
  (cmd_put shrincs_prf_log_loc (request.1 :: log))); first apply cmd_put_preserve_pre.
{ apply: shrincs_prf_keys_inv_put. by []. }
move=> []. fold @code_link.
case hm: (fxmss_sf_message_valid request.1); last first.
{ cbn [code_link]. apply r_ret. by move=> s0 s1 hi; split. }
case: st hsto hsto' => [table [kp [pk [sp next]]]] hsto hsto'.
cbn beta iota zeta.
case hp: request.2.
- apply: r_shrincs_prf_keys_common.
  unfold shrincs_prf_keyed_randomizer. ssprove_valid.
- case ha: (shape.shrincs_fxmss_select_leaf sp.1 sp.2 next) => [a|]; last first.
  { cbn [code_link]. apply r_ret. by move=> s0 s1 hi; split. }
  cbn [code_link bind].
  eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _)
    (cmd_put shrincs_prf_st_loc (Some (table,(kp,(pk,(sp,next.+1)))))));
    first apply cmd_put_preserve_pre.
  { move=> s0 s1 [hi hr]. exact: shrincs_prf_keys_inv_gen hi. }
  move=> []. fold @code_link.
  apply: r_shrincs_prf_keys_common.
  unfold shrincs_prf_keyed_randomizer, path_rom.shared_lookup. ssprove_valid.
Qed.

Lemma r_shrincs_prf_keys_forge bit candidate p0 p1 :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_keys_inv (s0,s1) ⦄
    shrincs_prf_forge_body bit candidate
    ≈ code_link (code_link (shrincs_prf_forge_body bit candidate) p0) p1
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_keys_inv (s0,s1) ⦄.
Proof.
rewrite /shrincs_prf_forge_body /shrincs_prf_check_body.
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get shrincs_prf_st_loc));
  first apply cmd_get_preserve_pre.
{ move=> s0 s1 [hi hr]. exact: hi shrincs_prf_st_loc (ltac:(fmap_solve)). }
move=> sto. fold @code_link.
apply: r_shrincs_prf_keys_common.
unfold path_rom.optional_lookup, path_rom.shared_lookup. ssprove_valid.
Qed.

Lemma shrincs_prf_keys_inv_invariant q b :
  Invariant shrincs_prf_locations
    (unionm shrincs_prf_locations
      (unionm (loc (R_prf_memo shrincs_khf_prf q))
        (loc (prf.PRF_game shrincs_khf_prf q b)))) shrincs_prf_keys_inv.
Proof.
rewrite /shrincs_prf_keys_inv.
apply Invariant_inv_conj.
- apply Invariant_heap_ignore.
  rewrite -fhas_fsubmap /shrincs_prf_keys_private.
  move=> kv hk. fmap_invert hk; reflexivity.
- apply SemiInvariant_relApp.
  + cbn [rel_in fst snd]. repeat split; reflexivity.
  + rewrite /rel_empty /shrincs_prf_keys_rel /=. by move=> _; split.
Qed.

Lemma shrincs_R_prf_real hedged q_s q_h bit :
  perfect shrincs_prf_interface (shrincs_keyed_game hedged q_s q_h bit)
    (shrincs_R_prf hedged q_s q_h bit ∘
      prf.PRF_game shrincs_khf_prf schedule.shrincs_prf_budget true).
Proof.
rewrite /shrincs_R_prf. ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ shrincs_prf_keys_inv).
- change (Invariant shrincs_prf_locations
    (unionm (unionm shrincs_prf_locations
      (loc (R_prf_memo shrincs_khf_prf schedule.shrincs_prf_budget)))
      (loc (prf.PRF_game shrincs_khf_prf schedule.shrincs_prf_budget true)))
    shrincs_prf_keys_inv).
  rewrite -unionmA. exact: shrincs_prf_keys_inv_invariant.
- intros id S T arg has. fmap_invert has.
  + rewrite !resolve_link /shrincs_keyed_game /shrincs_R_prf_memo !shrincs_prf_resolve_gen.
    apply: r_shrincs_prf_keys_gen.
    exact: (r_shrincs_prf_keys_table true).
  + rewrite !resolve_link /shrincs_keyed_game /shrincs_R_prf_memo !shrincs_prf_resolve_sign.
    exact: r_shrincs_prf_keys_sign.
  + rewrite !resolve_link /shrincs_keyed_game /shrincs_R_prf_memo !shrincs_prf_resolve_hash.
    apply: r_shrincs_prf_keys_common.
    unfold path_rom.hash_body, path_rom.shared_lookup. ssprove_valid.
  + rewrite !resolve_link /shrincs_keyed_game /shrincs_R_prf_memo !shrincs_prf_resolve_forge.
    exact: r_shrincs_prf_keys_forge.
Qed.

Lemma shrincs_R_prf_ideal hedged q_s q_h bit :
  perfect shrincs_prf_interface (shrincs_sampledkey_game hedged q_s q_h bit)
    (shrincs_R_prf hedged q_s q_h bit ∘
      prf.PRF_game shrincs_khf_prf schedule.shrincs_prf_budget false).
Proof.
rewrite /shrincs_R_prf. ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ shrincs_prf_keys_inv).
- change (Invariant shrincs_prf_locations
    (unionm (unionm shrincs_prf_locations
      (loc (R_prf_memo shrincs_khf_prf schedule.shrincs_prf_budget)))
      (loc (prf.PRF_game shrincs_khf_prf schedule.shrincs_prf_budget false)))
    shrincs_prf_keys_inv).
  rewrite -unionmA. exact: shrincs_prf_keys_inv_invariant.
- intros id S T arg has. fmap_invert has.
  + rewrite !resolve_link /shrincs_sampledkey_game /shrincs_R_prf_memo !shrincs_prf_resolve_gen.
    apply: r_shrincs_prf_keys_gen.
    exact: (r_shrincs_prf_keys_table false).
  + rewrite !resolve_link /shrincs_sampledkey_game /shrincs_R_prf_memo !shrincs_prf_resolve_sign.
    exact: r_shrincs_prf_keys_sign.
  + rewrite !resolve_link /shrincs_sampledkey_game /shrincs_R_prf_memo !shrincs_prf_resolve_hash.
    apply: r_shrincs_prf_keys_common.
    unfold path_rom.hash_body, path_rom.shared_lookup. ssprove_valid.
  + rewrite !resolve_link /shrincs_sampledkey_game /shrincs_R_prf_memo !shrincs_prf_resolve_forge.
    exact: r_shrincs_prf_keys_forge.
Qed.
