(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.message_simulation

    The persistent random-function table is coupled to the combined PRF
    memoizer. Its invocation count is bounded by admitted signing attempts,
    including after cache hits and invalid-message refusals. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo
  games.prf_memo_state games.prf_memo_coupling toolkit.relational_rules
  toolkit.hop_tactics.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.message.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_prf_msg_private : Locations :=
  [fmap shrincs_prf_randomizers_loc; prf_memo_tab_loc shrincs_khf_prf_msg;
    prf_memo_cnt_loc; prf.prf_k_loc shrincs_khf_prf_msg;
    prf.prf_qs_loc shrincs_khf_prf_msg].

Definition shrincs_prf_msg_rel q_s slack
    (local backend : chMap (kh_M shrincs_khf_prf_msg) (bytes 16))
    (qs : seq (kh_M shrincs_khf_prf_msg)) (cnt signed : nat) : Prop :=
  [/\ local = backend, prf_memo_log shrincs_khf_prf_msg backend qs cnt,
      cnt + slack <= signed & signed <= q_s].

Definition shrincs_prf_msg_inv q_s slack : precond :=
  heap_ignore shrincs_prf_msg_private ⋊
    rel_app [:: (lhs, shrincs_prf_randomizers_loc);
      (rhs, prf_memo_tab_loc shrincs_khf_prf_msg);
      (rhs, prf.prf_qs_loc shrincs_khf_prf_msg);
      (rhs, prf_memo_cnt_loc); (lhs, path_rom.ps_scnt_loc)]
      (shrincs_prf_msg_rel q_s slack).

Lemma shrincs_prf_msg_inv_put q_s slack (l : Location) (v : l) :
  l.1 \notin [:: shrincs_prf_randomizers_loc.1;
    (prf_memo_tab_loc shrincs_khf_prf_msg).1;
    (prf.prf_qs_loc shrincs_khf_prf_msg).1; prf_memo_cnt_loc.1;
    path_rom.ps_scnt_loc.1] ->
  put_pre_cond l v (shrincs_prf_msg_inv q_s slack).
Proof.
move=> hl.
rewrite /shrincs_prf_msg_inv.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
apply: put_pre_cond_rel_app.
by move: hl; rewrite /= !in_cons !orbF.
Qed.

Lemma shrincs_prf_msg_inv_ready q_s s0 s1 :
  shrincs_prf_msg_inv q_s 1 (s0,s1) -> shrincs_prf_msg_inv q_s 0 (s0,s1).
Proof.
move=> [hi hr]; split; first exact: hi.
rewrite /rel_app /get_side /= /shrincs_prf_msg_rel in hr *.
case: hr => he hl hb hq; split=> //.
rewrite addn0.
apply: leq_trans _ hb.
exact: leq_addr.
Qed.

Lemma shrincs_prf_msg_inv_charge q_s count s0 s1 :
  shrincs_prf_msg_inv q_s 0 (s0,s1) ->
  get_heap s0 path_rom.ps_scnt_loc = count -> count < q_s ->
  shrincs_prf_msg_inv q_s 1
    (set_heap s0 path_rom.ps_scnt_loc count.+1,
     set_heap s1 path_rom.ps_scnt_loc count.+1).
Proof.
move=> [hi hr] hs hb.
split; first exact: put_pre_cond_heap_ignore hi.
rewrite /rel_app /get_side /= /shrincs_prf_msg_rel in hr *.
rewrite get_set_heap_eq !get_set_heap_neq //.
case: hr => he hl hc hq; split=> //.
by rewrite addn1 ltnS; move: hc; rewrite addn0 hs.
Qed.

Lemma shrincs_prf_msg_inv_hit q_s s0 s1 :
  shrincs_prf_msg_inv q_s 1 (s0,s1) ->
  shrincs_prf_msg_inv q_s 0
    (s0, set_heap s1 prf_memo_cnt_loc (get_heap s1 prf_memo_cnt_loc).+1).
Proof.
move=> [hi hr]; split.
- apply: heap_ignore_set_r hi.
  by rewrite /shrincs_prf_msg_private !domm_set !in_fset1U /=.
- rewrite /rel_app /get_side /= /shrincs_prf_msg_rel in hr *.
  rewrite get_set_heap_eq !get_set_heap_neq //.
  case: hr => he hl hb hq; split=> //.
  + exact: prf_memo_log_hit hl.
  + by rewrite addn0; move: hb; rewrite addn1.
Qed.

Lemma shrincs_prf_msg_inv_insert q_s s0 s1 m y :
  shrincs_prf_msg_inv q_s 1 (s0,s1) ->
  shrincs_prf_msg_inv q_s 0
    (set_heap s0 shrincs_prf_randomizers_loc
      (setm (get_heap s0 shrincs_prf_randomizers_loc) m y),
     set_heap
       (set_heap
         (set_heap s1 prf_memo_cnt_loc (get_heap s1 prf_memo_cnt_loc).+1)
         (prf.prf_qs_loc shrincs_khf_prf_msg)
           (rcons (get_heap s1 (prf.prf_qs_loc shrincs_khf_prf_msg)) m))
       (prf_memo_tab_loc shrincs_khf_prf_msg)
         (setm (get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg)) m y)).
Proof.
move=> [hi hr]; split.
- apply: heap_ignore_set_l; first by rewrite /shrincs_prf_msg_private !domm_set !in_fset1U /=.
  do 3 (apply: heap_ignore_set_r; first by rewrite /shrincs_prf_msg_private !domm_set !in_fset1U /=).
  exact: hi.
- rewrite /rel_app /get_side /= /shrincs_prf_msg_rel in hr *.
  rewrite !get_set_heap_eq.
  rewrite -> (get_set_heap_neq _ (prf_memo_tab_loc shrincs_khf_prf_msg) _
    (prf.prf_qs_loc shrincs_khf_prf_msg) ltac:(reflexivity)).
  rewrite get_set_heap_eq.
  rewrite -> (get_set_heap_neq _ (prf_memo_tab_loc shrincs_khf_prf_msg) _
    prf_memo_cnt_loc ltac:(reflexivity)).
  rewrite -> (get_set_heap_neq _ (prf.prf_qs_loc shrincs_khf_prf_msg) _
    prf_memo_cnt_loc ltac:(reflexivity)).
  rewrite get_set_heap_eq.
  rewrite -> (get_set_heap_neq _ shrincs_prf_randomizers_loc _
    path_rom.ps_scnt_loc ltac:(reflexivity)).
  case: hr => he hl hb hq; split=> //.
  + by rewrite he.
  + exact: prf_memo_log_set hl.
  + by rewrite addn0; move: hb; rewrite addn1.
Qed.

Lemma r_shrincs_prf_randomizer_ideal q_s m :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_inv q_s 1 (s0,s1) ⦄
    shrincs_prf_randomizer m
    ≈ code_link (code_link (shrincs_prf_msg_query m)
        (R_prf_memo shrincs_khf_prf_msg q_s))
        (prf.PRF_game shrincs_khf_prf_msg q_s false)
    ⦃ fun '(y0,s0) '(y1,s1) => y0 = y1 /\ shrincs_prf_msg_inv q_s 0 (s0,s1) ⦄.
Proof.
apply rpre_hypothesis_rule => s0 s1 hi.
have [hh hr] := hi.
rewrite /rel_app /get_side /= /shrincs_prf_msg_rel in hr.
case: hr => he hl hc hq.
have hb : get_heap s1 prf_memo_cnt_loc < q_s.
{ apply: leq_trans _ hq. by move: hc; rewrite addn1. }
rewrite /shrincs_prf_msg_query /= bind_ret /shrincs_prf_randomizer.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1); last by [].
eapply (@r_get_remember_lhs (bytes 16) (bytes 16) shrincs_prf_randomizers_loc _ _
  (fun '(t0,t1) => t0=s0 /\ t1=s1) _) => tab.
eapply (@r_fact (bytes 16) (bytes 16) (tab = get_heap s0 shrincs_prf_randomizers_loc)
  (fun '(t0,t1) => (t0=s0 /\ t1=s1) /\ rem_lhs shrincs_prf_randomizers_loc tab (t0,t1))).
{ move=> t0 t1 [[h0 h1] ht]. subst t0. exact: esym ht. }
move=> ->.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1);
  last by move=> t0 t1 [h ht].
case hm: (getm (get_heap s0 shrincs_prf_randomizers_loc) m) => [y|].
- eapply r_pr_code_rhs with (c1' :=
    #put prf_memo_cnt_loc := (get_heap s1 prf_memo_cnt_loc).+1 ;; ret y).
  { move=> t0 t1 [h0 h1]. subst t1.
    rewrite Pr_code_put Pr_code_ret.
    apply (@prf_memo_link_hit shrincs_khf_prf_msg q_s false m y s1
      (get_heap s1 prf_memo_cnt_loc) erefl hb).
    by rewrite -he. }
  apply (@r_put_rhs (bytes 16) (bytes 16) prf_memo_cnt_loc
    (get_heap s1 prf_memo_cnt_loc).+1 _ _ (fun '(t0,t1) => t0=s0 /\ t1=s1)).
  apply r_ret.
  move=> t0 t1 [u [[-> ->] ->]]; split; first reflexivity.
  exact: shrincs_prf_msg_inv_hit hi.
- eapply r_pr_code_rhs with (c1' :=
    #put prf_memo_cnt_loc := (get_heap s1 prf_memo_cnt_loc).+1 ;;
    #put (prf.prf_qs_loc shrincs_khf_prf_msg) :=
      rcons (get_heap s1 (prf.prf_qs_loc shrincs_khf_prf_msg)) m ;;
    y ← dBytes 16 ;;
    #put (prf_memo_tab_loc shrincs_khf_prf_msg) :=
      setm (get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg)) m y ;;
    ret y).
  { move=> t0 t1 [h0 h1]. subst t1.
    have hm' : getm (get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg)) m = None
      by rewrite -he.
    rewrite (@prf_memo_link_miss shrincs_khf_prf_msg q_s false m s1
      (get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg))
      (get_heap s1 (prf.prf_qs_loc shrincs_khf_prf_msg)) (get_heap s1 prf_memo_cnt_loc)
      erefl erefl erefl hl hb hm').
    by rewrite /prf_memo_response bind_ret. }
  apply (@r_put_rhs (bytes 16) (bytes 16) prf_memo_cnt_loc
    (get_heap s1 prf_memo_cnt_loc).+1 _ _ (fun '(t0,t1) => t0=s0 /\ t1=s1)).
  apply r_put_rhs.
  eapply r_scheme_bind; first exact: prog_valid.
  move=> y.
  apply r_put_lhs.
  apply r_put_rhs.
  apply r_ret.
  move=> t0 t1 h.
  do 4 (let t := fresh "t" in case: h => t [h ->]).
  case: h => h0 h1; subst.
  split; first reflexivity.
  exact: shrincs_prf_msg_inv_insert hi.
Qed.

From Shrincs.internal.ssprove.shrincs Require Import prf.reduction.

Lemma shrincs_prf_msg_inv_invariant hedged q_s q_h bit :
  Invariant (loc (shrincs_post_prf_game hedged q_s q_h bit))
    (unionm (loc (shrincs_R_prf_msg_memo hedged q_s q_h bit))
      (unionm (loc (R_prf_memo shrincs_khf_prf_msg q_s))
        (loc (prf.PRF_game shrincs_khf_prf_msg q_s false))))
    (shrincs_prf_msg_inv q_s 0).
Proof.
rewrite /shrincs_prf_msg_inv.
ssprove_invariant.
cbv beta iota delta [shrincs_prf_msg_rel].
rewrite /rel_empty /=.
split.
- reflexivity.
- exact: prf_memo_log_empty.
- reflexivity.
- exact: leq0n.
Qed.

Definition shrincs_prf_msg_common_locations : Locations :=
  [fmap shrincs_prf_st_loc; shrincs_prf_log_loc; shrincs_prf_rom_loc;
    path_rom.ps_done_loc; path_rom.ps_hcnt_loc].

Lemma r_shrincs_prf_msg_common q_s slack {T : choiceType} (c : raw_code T) :
  ValidCode shrincs_prf_msg_common_locations [interface] c ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_inv q_s slack (s0,s1) ⦄ c ≈ c
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_inv q_s slack (s0,s1) ⦄.
Proof.
move=> vc.
eapply (@r_reflexivity_alt _ shrincs_prf_msg_common_locations
  (shrincs_prf_msg_inv q_s slack) c vc).
- move=> l hl s0 s1 [hi hr].
  apply: hi.
  by fmap_invert hl; fmap_solve.
- move=> l v hl.
  apply: shrincs_prf_msg_inv_put.
  by fmap_invert hl.
Qed.

Lemma r_shrincs_prf_msg_common_link q_s slack {T : choiceType}
    (c : raw_code T) p0 p1 :
  ValidCode shrincs_prf_msg_common_locations [interface] c ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_inv q_s slack (s0,s1) ⦄
    c ≈ code_link (code_link c p0) p1
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_inv q_s slack (s0,s1) ⦄.
Proof.
move=> vc.
rewrite !(code_link_scheme _ _ _ _ vc).
exact: r_shrincs_prf_msg_common vc.
Qed.

Lemma shrincs_prf_gen_common_valid sp :
  ValidCode shrincs_prf_msg_common_locations [interface]
    (shrincs_prf_gen_body shrincs_prf_uniform_keys (ret (zeros 16)) sp).
Proof. rewrite /shrincs_prf_gen_body; ssprove_valid. exact: shrincs_prf_uniform_keys_valid. Qed.

Lemma shrincs_prf_hash_common_valid q_h x :
  ValidCode shrincs_prf_msg_common_locations [interface]
    (path_rom.hash_body (shrincs_rom_scheme false) q_h x).
Proof. rewrite /path_rom.hash_body /path_rom.shared_lookup; ssprove_valid. Qed.

Lemma shrincs_prf_forge_common_valid bit candidate :
  ValidCode shrincs_prf_msg_common_locations [interface]
    (shrincs_prf_forge_body bit candidate).
Proof.
rewrite /shrincs_prf_forge_body /shrincs_prf_check_body
  /path_rom.optional_lookup /path_rom.shared_lookup.
ssprove_valid.
Qed.

Lemma r_shrincs_prf_msg_sign_ideal hedged q_s request :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_inv q_s 0 (s0,s1) ⦄
    shrincs_prf_sign_body (fun _ => shrincs_prf_randomizer) hedged q_s request
    ≈ code_link (code_link
        (shrincs_prf_sign_body (fun _ => shrincs_prf_msg_query) hedged q_s request)
        (R_prf_memo shrincs_khf_prf_msg q_s))
        (prf.PRF_game shrincs_khf_prf_msg q_s false)
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_inv q_s 0 (s0,s1) ⦄.
Proof.
rewrite /shrincs_prf_sign_body.
cbn [code_link bind].
eapply (@r_get_remember_lhs _ _ shrincs_prf_st_loc _ _ (shrincs_prf_msg_inv q_s 0) _) => sto.
eapply (r_get_rhs_known shrincs_prf_st_loc sto).
{ move=> s0 s1 [[hi hr] hs].
  have he := hi shrincs_prf_st_loc (ltac:(fmap_solve)).
  by rewrite -he; exact: hs. }
fold @code_link.
rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hsto hsto'.
case: sto hsto hsto' => [st|] hsto hsto'; last discriminate.
eapply r_get_remember_lhs => done.
eapply (r_get_rhs_known path_rom.ps_done_loc done).
{ move=> s0 s1 [[[hi hr] hs] hd].
  have he := hi path_rom.ps_done_loc (ltac:(fmap_solve)).
  by rewrite -he; exact: hd. }
fold @code_link.
rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hd _.
eapply r_get_remember_lhs => count.
eapply (r_get_rhs_known path_rom.ps_scnt_loc count).
{ move=> s0 s1 [[[[hi hr] hs] hd'] hc].
  have he := hi path_rom.ps_scnt_loc (ltac:(fmap_solve)).
  by rewrite -he; exact: hc. }
fold @code_link.
rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hb _.
apply r_put_lhs.
apply r_put_rhs.
eapply rpre_weaken_rule with (pre := fun '(s0,s1) => shrincs_prf_msg_inv q_s 1 (s0,s1)); last first.
{ move=> s0 s1 [u [[v [h ->]] ->]].
  case: h => [[[hi hs] hd'] hc].
  exact: shrincs_prf_msg_inv_charge hi hc hb. }
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get shrincs_prf_log_loc)); first apply cmd_get_preserve_pre.
{ move=> s0 s1 [hi hr]. exact: hi shrincs_prf_log_loc (ltac:(fmap_solve)). }
move=> log.
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _)
  (cmd_put shrincs_prf_log_loc (request.1 :: log))); first apply cmd_put_preserve_pre.
{ apply: shrincs_prf_msg_inv_put. by []. }
move=> [].
case hm: (fxmss_sf_message_valid request.1); last first.
{ cbn [code_link]. apply r_ret.
  move=> s0 s1 hi; split; first reflexivity.
  exact: shrincs_prf_msg_inv_ready hi. }
case: st hsto hsto' => [table [kp [pk [sp next]]]] hsto hsto'.
cbn beta iota zeta.
case hp: request.2.
- rewrite /getSome.
  fold @code_link.
  rewrite !code_link_bind
    !(code_link_scheme _ _ _ _ (prog_valid (shrincs_prf_msg_randomness hedged (slice pk 0 16)))).
  eapply r_scheme_bind; first exact: prog_valid.
  move=> random.
  rewrite !code_link_bind.
  eapply r_bind with (mid := fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_inv q_s 0 (s0,s1)).
  + rewrite !bind_ret.
    have h := r_shrincs_prf_randomizer_ideal q_s
      (inputs.shrincs_slh_prf_msg_input random
        (shrincs_sf_bound_message request.1.2 request.1.1 (slice pk 32 16))).
    rewrite /shrincs_prf_msg_query /= bind_ret in h.
    exact: h.
  + move=> y0 y1.
    cbn [code_link]. apply r_ret.
    by move=> s0 s1 [-> hi]; split.
- rewrite /getSome.
  case ha: (shape.shrincs_fxmss_select_leaf sp.1 sp.2 next) => [a|]; last first.
  { cbn [code_link]. apply r_ret.
    move=> s0 s1 hi; split; first reflexivity.
    exact: shrincs_prf_msg_inv_ready hi. }
  cbn [code_link bind].
  eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _)
    (cmd_put shrincs_prf_st_loc (Some (table,(kp,(pk,(sp,next.+1)))))));
    first apply cmd_put_preserve_pre.
  { apply: shrincs_prf_msg_inv_put. by []. }
  move=> [].
  fold @code_link.
  rewrite !code_link_bind.
  eapply r_bind with (mid := fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_inv q_s 0 (s0,s1)).
  + rewrite !bind_ret.
    have h := r_shrincs_prf_randomizer_ideal q_s
      (inputs.shrincs_fxmss_prf_msg_input (slice pk 0 16) a
        (shrincs_sf_bound_message request.1.2 request.1.1 (slice pk 16 16))).
    rewrite /shrincs_prf_msg_query /= bind_ret in h.
    exact: h.
  + move=> y0 y1.
    apply rpre_hypothesis_rule => s0 s1 [he hi].
    subst y0.
    eapply rpre_weaken_rule with (pre := fun '(t0,t1) => shrincs_prf_msg_inv q_s 0 (t0,t1));
      last by move=> t0 t1 [/= -> ->].
    apply: r_shrincs_prf_msg_common_link.
    rewrite /path_rom.shared_lookup.
    ssprove_valid.
Qed.

Lemma shrincs_R_prf_msg_ideal hedged q_s q_h bit :
  perfect shrincs_prf_interface (shrincs_post_prf_game hedged q_s q_h bit)
    (shrincs_R_prf_msg hedged q_s q_h bit ∘
      prf.PRF_game shrincs_khf_prf_msg q_s false).
Proof.
rewrite /shrincs_R_prf_msg.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (shrincs_prf_msg_inv q_s 0)).
- change (Invariant (loc (shrincs_post_prf_game hedged q_s q_h bit))
    (unionm (unionm (loc (shrincs_R_prf_msg_memo hedged q_s q_h bit))
      (loc (R_prf_memo shrincs_khf_prf_msg q_s)))
        (loc (prf.PRF_game shrincs_khf_prf_msg q_s false)))
    (shrincs_prf_msg_inv q_s 0)).
  rewrite -unionmA.
  exact: shrincs_prf_msg_inv_invariant.
- intros id S T arg has.
  fmap_invert has.
  + rewrite !resolve_link /shrincs_post_prf_game /shrincs_R_prf_msg_memo !shrincs_prf_resolve_gen.
    apply: r_shrincs_prf_msg_common_link.
    exact: shrincs_prf_gen_common_valid.
  + rewrite !resolve_link /shrincs_post_prf_game /shrincs_R_prf_msg_memo !shrincs_prf_resolve_sign.
    exact: r_shrincs_prf_msg_sign_ideal.
  + rewrite !resolve_link /shrincs_post_prf_game /shrincs_R_prf_msg_memo !shrincs_prf_resolve_hash.
    apply: r_shrincs_prf_msg_common_link.
    exact: shrincs_prf_hash_common_valid.
  + rewrite !resolve_link /shrincs_post_prf_game /shrincs_R_prf_msg_memo !shrincs_prf_resolve_forge.
    apply: r_shrincs_prf_msg_common_link.
    exact: shrincs_prf_forge_common_valid.
Qed.
