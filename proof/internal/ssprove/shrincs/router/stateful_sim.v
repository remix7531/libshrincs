(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** Oracle simulation for the stateful route. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  toolkit.sample_seq toolkit.relational_rules chain.ud.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.fxmss Require Import params games instance
  bridge.model bridge.adapter bound.canonical bound.post_prf prf.inputs prf.schedule prf.sampling
  shape scheme leaf.known_message.
From Shrincs.internal.ssprove.slh Require Import params model.xmss bridge.table.
From Shrincs.internal.ssprove.shrincs Require Import prf.inputs prf.schedule
  prf.sampling prf.substitution prf.model prf.message prf.experiment router.split
  router.stateful.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_stateful_randomizer_sf st a m :
  ⊢ ⦃ fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_live (s0,s1) /\
      get_heap s1 shrincs_fxmss_st_loc = Some st ⦄
    shrincs_prf_randomizer (shrincs_fxmss_prf_msg_input st.1.1.1 a m) ≈
    (table ← get shrincs_fxmss_rt_loc ;;
     r ← (match getm table (a,m) with
       | Some r => ret r | None => dBytes 16 end) ;;
     #put shrincs_fxmss_rt_loc := setm table (a,m) r ;;
     ret r)
  ⦃ fun '(r0,s0) '(r1,s1) => r0 = r1 /\
      (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
       shrincs_stateful_sim_live (s0,s1) /\
       get_heap s1 shrincs_fxmss_st_loc = Some st) ⦄.
Proof.
rewrite /shrincs_prf_randomizer.
eapply r_get_remember_lhs with (pre := fun '(s0,s1) =>
  heap_ignore shrincs_stateful_sim_private (s0,s1) /\
  shrincs_stateful_sim_live (s0,s1) /\
  get_heap s1 shrincs_fxmss_st_loc = Some st) => table0.
eapply r_get_remember_rhs => table1.
eapply (r_fact (getm table0 (shrincs_fxmss_prf_msg_input st.1.1.1 a m) =
  getm table1 (a,m))).
- move=> s0 s1 [[[hi [hl hs]] h0] h1].
  have hc := proj2 hl.
  rewrite /shrincs_stateful_sim_randomizers /rel_app /get_side in hc.
  cbn [fst snd] in hc.
  rewrite hs in hc.
  have he := proj1 hc a m.
  rewrite /rem_inv /get_side /= in h0 h1.
  by rewrite h0 h1 in he.
- move=> he.
  rewrite he.
  case hm: (getm table1 (a,m)) => [r|].
  + cbn [bind].
    rewrite (setmI hm).
    apply: r_put_rhs.
    apply: r_ret.
    move=> s0 s1 [s1' [[[[hi [hl hs]] h0] h1] ->]].
    rewrite /rem_inv /get_side /= in h1.
    split; first reflexivity.
    split.
    * apply: heap_ignore_set_r hi.
      by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
        /shrincs_fxmss_locs !domm_set !in_fset1U eqxx ?orbT.
    * split; last by rewrite get_set_heap_neq.
      move: hl.
      rewrite /shrincs_stateful_sim_live /inv_conj
        /shrincs_stateful_sim_keys /shrincs_stateful_sim_logs
        /shrincs_stateful_sim_sign_count /shrincs_stateful_sim_hash_count
        /shrincs_stateful_sim_flags /shrincs_stateful_sim_rom
        /shrincs_stateful_sim_randomizers /rel_app /get_side.
      cbn [fst snd].
      rewrite -h1.
      repeat match goal with | |- context[get_heap (set_heap ?h ?l ?v) ?l'] => first [rewrite (get_set_heap_eq h l v) | rewrite (get_set_heap_neq h l v l' ltac:(reflexivity))] end.
by [].

  + eapply (r_scheme_bind (dBytes 16)); first exact: prog_valid.
    move=> r.
    apply: r_put_lhs.
    apply: r_put_rhs.
    apply: r_ret.
    move=> s0 s1 [s1' [[s0' [[[[hi [hl hs]] h0] h1] ->]] ->]].
    rewrite /rem_inv /get_side /= in h0 h1.
    rewrite -h0 -h1.
    split; first reflexivity.
    split.
    * apply: heap_ignore_set_l.
      -- by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
           /shrincs_prf_locations !domm_set !in_fset1U eqxx ?orbT.
      -- apply: heap_ignore_set_r hi.
         by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
           /shrincs_fxmss_locs !domm_set !in_fset1U eqxx ?orbT.
    * split; first exact: shrincs_stateful_sim_live_randomizers_sf hs hl.
      by rewrite get_set_heap_neq.
Qed.

Lemma shrincs_stateful_sim_live_next s0 s1 table msgkey pk sp n :
  get_heap s0 shrincs_prf_st_loc = Some (table,(msgkey,(pk,(sp,n)))) ->
  shrincs_stateful_sim_live (s0,s1) ->
  shrincs_stateful_sim_live
    (set_heap s0 shrincs_prf_st_loc (Some (table,(msgkey,(pk,(sp,n.+1))))),
     set_heap s1 shrincs_fxmss_next_loc
       (get_heap s1 shrincs_fxmss_next_loc).+1).
Proof.
move=> hs.
rewrite /shrincs_stateful_sim_live /inv_conj.
move=> [[[[[[hk hl] hsc] hh] hf] hr] hc].
have hk' := shrincs_stateful_sim_keys_next s0 s1 table msgkey pk sp n hs hk.
repeat split; try exact hk'.
all: move: hl hsc hh hf hr hc.
all: rewrite /shrincs_stateful_sim_logs /shrincs_stateful_sim_sign_count
  /shrincs_stateful_sim_hash_count /shrincs_stateful_sim_flags
  /shrincs_stateful_sim_rom /shrincs_stateful_sim_randomizers /rel_app /get_side.
all: cbn [fst snd].
all: rewrite !get_set_heap_neq.
all: try reflexivity.
all: tauto.
Qed.

Lemma shrincs_stateful_sign_couple hedged q_s q_h request :
  ⊢ ⦃ fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_live (s0,s1) ⦄
    shrincs_prf_sign_body (fun _ => shrincs_prf_randomizer) hedged q_s request ≈
    code_link (shrincs_stateful_sign_body hedged q_s request)
      (G_forge_randomized shrincs_fxmss_sha256
        (shrincs_fxmss_resources_of q_s q_h) true)
  ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\
      (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
       shrincs_stateful_sim_live (s0,s1)) ⦄.
Proof.
rewrite /shrincs_prf_sign_body /shrincs_stateful_sign_body.
cbn [getSome code_link].
eapply r_get_remember_lhs with
  (pre := fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_live (s0,s1)) => full.
eapply r_get_remember_rhs => routed.
eapply (r_fact (isSome full = isSome routed)).
{ move=> s0 s1 [[[hi hl] hf] hr].
have hk := proj1 (proj1 (proj1 (proj1 (proj1 (proj1 hl))))).
rewrite /shrincs_stateful_sim_keys /rel_app /get_side in hk.
cbn [fst snd] in hk.
rewrite /rem_inv /get_side /= in hf hr.
rewrite hf hr in hk.
exact: (proj1 (shrincs_stateful_sim_state_flags _ _ _ _ _ _ _ hk)).
} move=> hsome.
case: full hsome => [[table [msgkey [pk [sp n]]]]|];
  case: routed => [[sl rpk]|] => hsome.
2,3: discriminate.
2: { cbn [obind code_link bind].
exact: r_fail.
} cbn [obind code_link bind fst snd].
eapply (r_fact (pk = rpk)).
{ move=> s0 s1 [[[hi hl] hf] hr].
have hk := proj1 (proj1 (proj1 (proj1 (proj1 (proj1 hl))))).
rewrite /shrincs_stateful_sim_keys /rel_app /get_side in hk.
cbn [fst snd] in hk.
rewrite /rem_inv /get_side /= in hf hr.
rewrite hf hr /shrincs_stateful_sim_state in hk.
case: (get_heap s1 shrincs_fxmss_st_loc) hk => [ist|] //.
case: ist => [[[pp partner] root] isp].
exact: (fun h => proj1 h).
} move=> <-.
eapply r_get_remember_lhs => done.
eapply r_get_remember_rhs => rdone.
eapply (r_fact (done = false /\ rdone = false)).
{ move=> s0 s1 [[[[[hi hl] hf] hr] hd] hrd].
have hflags := proj2 (proj1 (proj1 hl)).
rewrite /shrincs_stateful_sim_flags /rel_app /get_side in hflags.
cbn [fst snd] in hflags.
rewrite /rem_inv /get_side /= in hd hrd.
rewrite hd hrd in hflags.
exact (conj (proj1 hflags) (proj1 (proj2 hflags))).
} move=> [-> ->].
cbn [negb assertD code_link].
eapply r_get_remember_lhs => count.
eapply (r_get_rhs_known shrincs_stateful_scnt_loc count).
{ move=> s0 s1 [[[[[[hi hl] hf] hr] hd] hrd] hc].
have hs := proj2 (proj1 (proj1 (proj1 (proj1 hl)))).
rewrite /shrincs_stateful_sim_sign_count /rel_app /get_side in hs.
cbn [fst snd] in hs.
rewrite /rem_inv /get_side /= in hc.
by rewrite -(proj1 hs) hc.
} case hb: (count < q_s).
2: { cbn [assertD code_link].
exact: r_fail.
} cbn [assertD code_link].
apply: r_put_lhs.
apply: r_put_rhs.
eapply r_get_remember_lhs => log.
eapply r_get_remember_rhs => rlog.
apply: r_put_lhs.
apply: r_put_rhs.
eapply rpre_weaken_rule with
 (pre := fun '(s0,s1) =>
   (heap_ignore shrincs_stateful_sim_private (s0,s1) /\ shrincs_stateful_sim_live (s0,s1)) /\
   get_heap s0 shrincs_prf_st_loc = Some (table,(msgkey,(pk,(sp,n)))) /\
   get_heap s1 shrincs_stateful_st_loc = Some (sl,pk) /\
   get_heap s1 shrincs_fxmss_scnt_loc < get_heap s0 path_rom.ps_scnt_loc /\
   get_heap s0 path_rom.ps_scnt_loc <= q_s /\
   request.1 \in get_heap s0 shrincs_prf_log_loc).
2: { move=> s0 s1 H.
 destruct H as [s1a [H E1]].
subst s1.
destruct H as [s0a [H E0]].
subst s0.
destruct H as [[H hlog] hrlog].
destruct H as [s1b [H E1]].
subst s1a.
destruct H as [s0b [H E0]].
subst s0a.
destruct H as [[[[[hinv hf] hr] hd] hrd] hc].
have hcount := proj2 (proj1 (proj1 (proj1 (proj1 (proj2 hinv))))).
rewrite /shrincs_stateful_sim_sign_count /rel_app /get_side in hcount.
cbn [fst snd] in hcount.
rewrite /rem_inv /get_side /= in hf hr hc hlog hrlog.
rewrite get_set_heap_neq // in hlog.
rewrite get_set_heap_neq // in hrlog.
have hst : isSome (get_heap s1b shrincs_stateful_st_loc) by rewrite hr.
have hnew := shrincs_stateful_sim_heap_sign_charge s0b s1b request.1 hst hinv.
rewrite /shrincs_stateful_sim_sign_charge_l /shrincs_stateful_sim_sign_charge_r in hnew.
rewrite -(proj1 hcount) hc hlog hrlog in hnew.
split; first exact hnew.
repeat split.
- by rewrite !get_set_heap_neq.
- by rewrite !get_set_heap_neq.
- repeat match goal with | |- context[get_heap (set_heap ?h ?l ?v) ?l'] => first [rewrite (get_set_heap_eq h l v) | rewrite (get_set_heap_neq h l v l' ltac:(reflexivity))] end.
by rewrite ltnS -hc; exact: (proj2 hcount).
- by rewrite get_set_heap_neq // get_set_heap_eq.
- by rewrite get_set_heap_eq in_cons eqxx.
} case hvalid: (fxmss_sf_message_valid request.1).
2: { cbn [code_link].
apply: r_ret.
by move=> s0 s1 [hi _].
} cbn [fst snd].
case hroute: request.2.
- apply rpre_hypothesis_rule => s0 s1 [[hi hl] [hf [hr hrest]]].
have hk := proj1 (proj1 (proj1 (proj1 (proj1 (proj1 hl))))).
rewrite /shrincs_stateful_sim_keys /rel_app /get_side in hk.
cbn [fst snd] in hk.
rewrite hf hr /shrincs_stateful_sim_state in hk.
case hist: (get_heap s1 shrincs_fxmss_st_loc) hk => [ist|] hk; last contradiction.
case: ist hist hk => [[[pp partner] root] isp] hist hk.
destruct hk as [hpk [hsp [hn [hlegal [hpp [hroot [htable [hkeys hseeds]]]]]]]].
have heq r : shrincs_prf_stateless_signature (slice pk 0 16)
      (slice pk 16 16) (slice pk 32 16) table r request.1 =
    shrincs_prf_stateless_signature (slice pk 0 16)
      (slice pk 16 16) (slice pk 32 16) sl r request.1.
{ rewrite htable hpp.
exact: shrincs_stateful_stateless_signature_union.
} cbn [getSome fst snd].
eapply rpre_weaken_rule with (pre := fun '(t0,t1) =>
    heap_ignore shrincs_stateful_sim_private (t0,t1) /\
    shrincs_stateful_sim_live (t0,t1) /\
    get_heap t1 shrincs_fxmss_st_loc = Some ((pp,partner,root),isp)).
2: { move=> t0 t1 [/= -> ->].
exact (conj hi (conj hl hist)).
}  fold @code_link.
rewrite code_link_bind.
rewrite (code_link_scheme _ _ _ _ (prog_valid (shrincs_prf_msg_randomness hedged (slice pk 0 16)))).
eapply r_scheme_bind; first exact: prog_valid.
move=> random.
rewrite code_link_bind.
have hlink : code_link (shrincs_stateful_randomizer
    (shrincs_slh_prf_msg_input random
      (shrincs_sf_bound_message request.1.2 request.1.1 (slice pk 32 16))))
    (G_forge_randomized shrincs_fxmss_sha256 (shrincs_fxmss_resources_of q_s q_h) true) =
    shrincs_stateful_randomizer (shrincs_slh_prf_msg_input random
      (shrincs_sf_bound_message request.1.2 request.1.1 (slice pk 32 16))).
{ rewrite /shrincs_stateful_randomizer.
cbn [code_link].
congr (getr _ _).
apply: functional_extensionality => rt.
case: (getm rt _) => [r|]; first reflexivity.
rewrite code_link_bind (code_link_scheme _ _ _ _ (prog_valid (dBytes 16))).
reflexivity.
} rewrite hlink.
eapply r_bind with (mid := fun '(r0,t0) '(r1,t1) => r0 = r1 /\
    (heap_ignore shrincs_stateful_sim_private (t0,t1) /\
     shrincs_stateful_sim_live (t0,t1) /\
     get_heap t1 shrincs_fxmss_st_loc = Some ((pp,partner,root),isp))).
+ exact: shrincs_stateful_randomizer_sl.
+ move=> r0 r1.
cbn [code_link].
apply: r_ret.
move=> t0 t1 [-> [hignore [hlive histate]]].
split; last exact (conj hignore hlive).
by rewrite heq.
- cbn [getSome fst snd code_link].
rewrite bind_ret.
apply rpre_hypothesis_rule => s0 s1 [[hi hl] [hf [hr [hsc [hbudget hlogmem]]]]].
have hk := proj1 (proj1 (proj1 (proj1 (proj1 (proj1 hl))))).
rewrite /shrincs_stateful_sim_keys /rel_app /get_side in hk.
cbn [fst snd] in hk.
rewrite hf hr /shrincs_stateful_sim_state in hk.
case hist: (get_heap s1 shrincs_fxmss_st_loc) hk => [ist|] hk; last contradiction.
case: ist hist hk => [[[pp partner] root] isp] hist hk.
destruct hk as [hpk [hsp [hn [hlegal [hpp [hroot [htable [hkeys hseeds]]]]]]]].
rewrite -hsp in hist.
lazymatch goal with |- ⊢ ⦃ _ ⦄ ?c ≈ _ ⦃ _ ⦄ =>
  remember c as public_sign eqn:hpublic_sign end.
rewrite /G_forge_randomized /G_forge /resolve /= coerce_kleisliE.
rewrite hpublic_sign.
clear hpublic_sign public_sign.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0 = s0 /\ t1 = s1).
2: by move=> t0 t1.
eapply (r_get_rhs_known shrincs_fxmss_st_loc (Some ((pp,partner,root),sp))
  (fun '(t0,t1) => t0 = s0 /\ t1 = s1)).
{ by move=> t0 t1 [_ ->].
} cbn [getSome obind assertD bind fst snd].
cbn [isSome assertD getSome].
eapply (r_get_rhs_known shrincs_fxmss_done_loc false (fun '(t0,t1) => t0 = s0 /\ t1 = s1)).
{ move=> t0 t1 [_ ->].
have hflags := proj2 (proj1 (proj1 hl)).
rewrite /shrincs_stateful_sim_flags /rel_app /get_side in hflags.
cbn [fst snd] in hflags.
exact: (proj2 (proj2 hflags)).
} cbn [negb assertD].
eapply (r_get_rhs_known shrincs_fxmss_scnt_loc (get_heap s1 shrincs_fxmss_scnt_loc)
  (fun '(t0,t1) => t0 = s0 /\ t1 = s1)).
{ by move=> t0 t1 [_ ->].
} have hbudget' := leq_trans hsc hbudget.
rewrite hbudget'.
cbn [assertD].
eapply (r_get_rhs_known shrincs_fxmss_log_loc (get_heap s1 shrincs_fxmss_log_loc)
  (fun '(t0,t1) => t0 = s0 /\ t1 = s1)).
{ by move=> t0 t1 [_ ->].
}  eapply r_put_rhs with (pre := fun '(t0,t1) => t0 = s0 /\ t1 = s1).
apply: r_put_rhs.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0 = s0 /\
  t1 = set_heap (set_heap s1 shrincs_fxmss_scnt_loc
    (get_heap s1 shrincs_fxmss_scnt_loc).+1) shrincs_fxmss_log_loc
    (shrincs_fxmss_rom_embed_message (slice pk 16 16) request.1 ::
      get_heap s1 shrincs_fxmss_log_loc)).
2: { move=> t0 t1 [t1a [[t1b [[-> ->] ->]] ->]].
split; reflexivity.
} rewrite /shrincs_fxmss_message_valid shrincs_fxmss_rom_embed_message_valid hvalid.
eapply (r_get_rhs_known shrincs_fxmss_next_loc n
  (fun '(t0,t1) => t0 = s0 /\
    t1 = set_heap (set_heap s1 shrincs_fxmss_scnt_loc
      (get_heap s1 shrincs_fxmss_scnt_loc).+1) shrincs_fxmss_log_loc
      (shrincs_fxmss_rom_embed_message (slice pk 16 16) request.1 ::
        get_heap s1 shrincs_fxmss_log_loc))).
{ move=> t0 t1 [_ ->].
by rewrite !get_set_heap_neq // -hn.
} have hforward : heap_ignore shrincs_stateful_sim_private
  (s0, set_heap (set_heap s1 shrincs_fxmss_scnt_loc
    (get_heap s1 shrincs_fxmss_scnt_loc).+1) shrincs_fxmss_log_loc
    (shrincs_fxmss_rom_embed_message (slice pk 16 16) request.1 ::
      get_heap s1 shrincs_fxmss_log_loc)) /\
  shrincs_stateful_sim_live
  (s0, set_heap (set_heap s1 shrincs_fxmss_scnt_loc
    (get_heap s1 shrincs_fxmss_scnt_loc).+1) shrincs_fxmss_log_loc
    (shrincs_fxmss_rom_embed_message (slice pk 16 16) request.1 ::
      get_heap s1 shrincs_fxmss_log_loc)).
{ split.
- do 2 (apply: heap_ignore_set_r; first
      by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
        /shrincs_fxmss_locs !domm_set !in_fset1U eqxx ?orbT).
exact hi.
- move: hl.
rewrite /shrincs_stateful_sim_live /inv_conj
      /shrincs_stateful_sim_keys /shrincs_stateful_sim_logs
      /shrincs_stateful_sim_sign_count /shrincs_stateful_sim_hash_count
      /shrincs_stateful_sim_flags /shrincs_stateful_sim_rom
      /shrincs_stateful_sim_randomizers /rel_app /get_side.
cbn [fst snd].
repeat match goal with | |- context[get_heap (set_heap ?h ?l ?v) ?l'] => first [rewrite (get_set_heap_eq h l v) | rewrite (get_set_heap_neq h l v l' ltac:(reflexivity))] end.
move=> [[[[[[hk [he [hsub hempty]]] [hc hbound]] hh] hflags] hrom] hcache].
split; last exact hcache.
split; last exact hrom.
split; last exact hflags.
split; last exact hh.
split; last by split.
split; first exact hk.
split; first exact he.
split; last exact hempty.
move=> x.
rewrite in_cons => /orP [/eqP ->|hx]; last exact: hsub hx.
rewrite hr /shrincs_stateful_sim_partner.
apply/mapP.
exists request.1; first exact hlogmem.
reflexivity.
} case ha: (shrincs_fxmss_select_leaf sp.1 sp.2 n) => [a|].
2: { apply: r_ret.
move=> t0 t1 [-> ->].
by split.
} set s1c := set_heap (set_heap s1 shrincs_fxmss_scnt_loc
  (get_heap s1 shrincs_fxmss_scnt_loc).+1) shrincs_fxmss_log_loc
  (shrincs_fxmss_rom_embed_message (slice pk 16 16) request.1 ::
    get_heap s1 shrincs_fxmss_log_loc) in hforward *.
eapply r_put_lhs with (pre := fun '(t0,t1) => t0 = s0 /\ t1 = s1c).
apply: r_put_rhs.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) =>
  t0 = set_heap s0 shrincs_prf_st_loc (Some (table,(msgkey,(pk,(sp,n.+1))))) /\
  t1 = set_heap s1c shrincs_fxmss_next_loc n.+1).
2: { move=> t0 t1 [t1a [[t0a [[-> ->] ->]] ->]].
split; reflexivity.
} have hseeds' := hseeds.
case hks: (get_heap s1 shrincs_fxmss_ks_loc) hseeds' => [ks|] hseeds'; last by case: hseeds'.
case hkp: (get_heap s1 shrincs_fxmss_kp_loc) hseeds' => [kp|] hseeds'; last by case: hseeds'.
eapply (r_get_rhs_known shrincs_fxmss_ks_loc (Some ks)
 (fun '(t0,t1) =>
  t0 = set_heap s0 shrincs_prf_st_loc (Some (table,(msgkey,(pk,(sp,n.+1))))) /\
  t1 = set_heap s1c shrincs_fxmss_next_loc n.+1)).
{ move=> t0 t1 [_ ->].
by rewrite /s1c !get_set_heap_neq.
} cbn [getSome isSome assertD].
eapply (r_get_rhs_known shrincs_fxmss_kp_loc (Some kp)
 (fun '(t0,t1) =>
  t0 = set_heap s0 shrincs_prf_st_loc (Some (table,(msgkey,(pk,(sp,n.+1))))) /\
  t1 = set_heap s1c shrincs_fxmss_next_loc n.+1)).
{ move=> t0 t1 [_ ->].
by rewrite /s1c !get_set_heap_neq.
} cbn [getSome isSome assertD].
eapply (r_get_rhs_known shrincs_fxmss_keys_loc (get_heap s1 shrincs_fxmss_keys_loc)
 (fun '(t0,t1) =>
  t0 = set_heap s0 shrincs_prf_st_loc (Some (table,(msgkey,(pk,(sp,n.+1))))) /\
  t1 = set_heap s1c shrincs_fxmss_next_loc n.+1)).
{ move=> t0 t1 [_ ->].
by rewrite /s1c !get_set_heap_neq.
} have hnext := shrincs_stateful_sim_live_next s0 s1c table msgkey pk sp n hf (proj2 hforward).
have hnc : get_heap s1c shrincs_fxmss_next_loc = n.
{ by rewrite /s1c !get_set_heap_neq // -hn.
} rewrite hnc in hnext.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) =>
  heap_ignore shrincs_stateful_sim_private (t0,t1) /\
  shrincs_stateful_sim_live (t0,t1) /\
  get_heap t1 shrincs_fxmss_st_loc = Some ((pp,partner,root),sp)).
2: { move=> t0 t1 [-> ->].
split.
- apply: heap_ignore_set_l; first
      by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
        /shrincs_prf_locations !domm_set !in_fset1U eqxx ?orbT.
apply: heap_ignore_set_r; last exact: (proj1 hforward).
by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
      /shrincs_fxmss_locs !domm_set !in_fset1U eqxx ?orbT.
- split; first exact hnext.
by rewrite /s1c !get_set_heap_neq.
} rewrite hpp hroot.
rewrite /shrincs_fxmss_bound_message shrincs_fxmss_rom_embed_message_bound.
set payload := shrincs_sf_bound_message request.1.2 request.1.1 (slice pk 16 16).
have hnorm (rt : chMap (shrincs_fxmss_coord × shrincs_fxmss_bytes) (bytes 16))
  (k : bytes 16 -> raw_code ('option shrincs_signature)) :
  (ro ← (match getm rt (a,payload) with
    | Some r => ret (Some r) | None => r ← dBytes 16 ;; ret (Some r) end) ;;
   match ro with Some r => k r | None => ret None end) =
  (r ← (match getm rt (a,payload) with Some r => ret r | None => dBytes 16 end) ;;
   k r).
{ case: (getm rt (a,payload)) => [r|]; first reflexivity.
by rewrite bind_assoc.
} lazymatch goal with |- ⊢ ⦃ _ ⦄ _ ≈ ?c ⦃ _ ⦄ =>
  have hnormalized : c =
    (rt ← get shrincs_fxmss_rt_loc ;;
     r ← (match getm rt (a,payload) with Some r => ret r | None => dBytes 16 end) ;;
     #put shrincs_fxmss_rt_loc := setm rt (a,payload) r ;;
     md ← shrincs_fxmss_lookup shrincs_fxmss_sha256 (r,((pp,root),(a,payload))) ;;
     match shrincs_fxmss_sign shrincs_fxmss_sha256 md
       (fun x => odflt [::] (getm (get_heap s1 shrincs_fxmss_keys_loc) x))
       a.2 a.1 pp sp.1 (uint U8 sp.2) with
     | Some sg => ret (shrincs_sf_encode a.1 r a.2 sg) | None => ret None end)
end.
{ congr (getr _ _).
apply: functional_extensionality => rt.
exact: hnorm.
} rewrite hnormalized.
pose memo : raw_code (bytes 16) :=
  (rt ← get shrincs_fxmss_rt_loc ;;
   r ← (match getm rt (a,payload) with Some r => ret r | None => dBytes 16 end) ;;
   #put shrincs_fxmss_rt_loc := setm rt (a,payload) r ;; ret r).
pose finish r : raw_code ('option shrincs_signature) :=
  (md ← shrincs_fxmss_lookup shrincs_fxmss_sha256 (r,((pp,root),(a,payload))) ;;
   match shrincs_fxmss_sign shrincs_fxmss_sha256 md
     (fun x => odflt [::] (getm (get_heap s1 shrincs_fxmss_keys_loc) x))
     a.2 a.1 pp sp.1 (uint U8 sp.2) with
   | Some sg => ret (shrincs_sf_encode a.1 r a.2 sg) | None => ret None end).
lazymatch goal with |- ⊢ ⦃ _ ⦄ _ ≈ ?c ⦃ _ ⦄ =>
 have hgroup : c = (r ← memo ;; finish r) end.
{ rewrite /memo.
cbn [bind].
congr (getr _ _).
apply: functional_extensionality => rt.
by rewrite bind_assoc.
} rewrite hgroup.
eapply r_bind with
 (mid := fun '(r0,t0) '(r1,t1) => r0 = r1 /\
   (heap_ignore shrincs_stateful_sim_private (t0,t1) /\
    shrincs_stateful_sim_live (t0,t1) /\
    get_heap t1 shrincs_fxmss_st_loc = Some ((pp,partner,root),sp))).
+ exact: (shrincs_stateful_randomizer_sf ((pp,partner,root),sp) a payload).
+ move=> r0 r1.
eapply (r_fact (r0 = r1) (fun '(t0,t1) => r0 = r1 /\
    (heap_ignore shrincs_stateful_sim_private (t0,t1) /\
     shrincs_stateful_sim_live (t0,t1) /\
     get_heap t1 shrincs_fxmss_st_loc = Some ((pp,partner,root),sp))));
    first by move=> t0 t1 [he _].
move=> <-.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) =>
    heap_ignore shrincs_stateful_sim_private (t0,t1) /\
    shrincs_stateful_sim_live (t0,t1)).
2: by move=> t0 t1 [_ [hh [hv _]]].
rewrite /finish.
set x := (r0, ((pp,root),(a,payload))) : shrincs_fxmss_hmsg_input.
have hx : fxmss_sf_hash_valid (shrincs_fxmss_rom_hash_encode x).
{ apply: shrincs_fxmss_rom_hash_encode_valid.
change (BinInt.Z.leb (BinInt.Z.of_nat (size payload))
      (BinInt.Z.sub (BinInt.Z.pow 2 61) 111)).
exact: shrincs_fxmss_rom_bound_message_valid hvalid.
} have hc := shrincs_stateful_rom_lookup_couple (shrincs_fxmss_rom_hash_encode x) hx.
rewrite /shrincs_fxmss_rom_internal_query shrincs_fxmss_rom_hash_encodeK in hc.
eapply r_bind with (mid := fun '(md0,t0) '(md1,t1) => md0 = md1 /\
    (heap_ignore shrincs_stateful_sim_private (t0,t1) /\
      shrincs_stateful_sim_live (t0,t1))).
* exact: hc.
* move=> md0 md1.
have he := @shrincs_stateful_stateful_signature_union pp sp.1 sp.2
      (get_heap s1 shrincs_fxmss_keys_loc) sl n a r0 md0 ha.
have hspair : (sp.1,sp.2) = sp by destruct sp.
rewrite hspair in he.
have he' := he hkeys.
rewrite -htable in he'.
rewrite he'.
eapply (r_fact (md0 = md1) (fun '(t0,t1) => md0 = md1 /\
      (heap_ignore shrincs_stateful_sim_private (t0,t1) /\
       shrincs_stateful_sim_live (t0,t1)))); first by move=> t0 t1 [heq _].
move=> <-.
case: shrincs_fxmss_sign => [sg|]; apply: r_ret;
      by move=> t0 t1 [_ hinv].
Qed.

Lemma shrincs_stateful_terminal_rom_lookup x :
  fxmss_sf_hash_valid x ->
  ⊢ ⦃ fun '(s0,s1) =>
    (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_done (s0,s1)) /\
    shrincs_stateful_sim_rom (s0,s1) ⦄
    path_rom.shared_lookup (shrincs_rom_scheme false) x ≈
    shrincs_fxmss_lookup shrincs_fxmss_sha256 (shrincs_fxmss_rom_internal_query x)
  ⦃ fun '(md0,s0) '(md1,s1) => md0 = md1 /\
    (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_done (s0,s1)) ⦄.
Proof.
move=> hx.
rewrite /path_rom.shared_lookup /shrincs_fxmss_lookup.
eapply r_get_remember_lhs with (pre := fun '(s0,s1) =>
    (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_done (s0,s1)) /\
    shrincs_stateful_sim_rom (s0,s1)) => mp.
eapply r_get_remember_rhs => mi.
eapply (r_fact (getm mp x = getm mi (shrincs_fxmss_rom_internal_query x))).
{ move=> s0 s1 [[[[hi hd] hr] hp] hm].
rewrite /shrincs_stateful_sim_rom /rel_app /get_side in hr.
cbn [fst snd] in hr.
have he := hr x hx.
rewrite /rem_inv /get_side /= in hp hm.
by rewrite hp hm in he.
} move=> he.
rewrite -he.
case: (getm mp x) => [md|].
- apply: r_ret.
by move=> s0 s1 [[[hi hr] hp] hm].
- eapply (r_scheme_bind (dBytes 32)); first exact: prog_valid.
move=> md.
apply: r_put_lhs.
apply: r_put_rhs.
apply: r_ret.
move=> s0 s1 [s1a [[s0a [[[[[hi hd] hr] hp] hm] ->]] ->]].
split; first reflexivity.
split.
+ apply: heap_ignore_set_l; first
      by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
        /shrincs_prf_locations !domm_set !in_fset1U eqxx ?orbT.
apply: heap_ignore_set_r hi.
by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
      /shrincs_fxmss_locs !domm_set !in_fset1U eqxx ?orbT.
+ move: hd.
rewrite /shrincs_stateful_sim_done /shrincs_stateful_sim_flags /rel_app /get_side.
cbn [fst snd].
by rewrite !get_set_heap_neq.
Qed.

Lemma shrincs_stateful_terminal_lookup_discard x :
  ⊢ ⦃ fun '(s0,s1) =>
    heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_done (s0,s1) ⦄
    (md ← path_rom.shared_lookup (shrincs_rom_scheme false) x ;; ret false) ≈
    ret false
  ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\
    (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_done (s0,s1)) ⦄.
Proof.
rewrite /path_rom.shared_lookup.
cbn [bind].
eapply r_get_remember_lhs with (pre := fun '(s0,s1) =>
    heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_done (s0,s1)) => mp.
case: (getm mp x) => [md|].
- apply: r_ret.
by move=> s0 s1 [hi _].
- rewrite bind_assoc.
cbn [bind].
apply: rsymmetry.
eapply shrincs_stateful_sample_bytes_rhs => md.
eapply r_put_rhs with (pre := fun '(s1,s0) =>
  (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
   shrincs_stateful_sim_done (s0,s1)) /\ get_heap s0 shrincs_prf_rom_loc = mp).
apply: r_ret.
move=> s0 s1 [s1a [[[hi hd] hm] ->]].
split; first reflexivity.
split.
+ apply: heap_ignore_set_l hi.
by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
    /shrincs_prf_locations !domm_set !in_fset1U eqxx ?orbT.
+ move: hd.
rewrite /shrincs_stateful_sim_done /shrincs_stateful_sim_flags /rel_app /get_side.
cbn [fst snd].
by rewrite !get_set_heap_neq.
Qed.

Lemma shrincs_stateful_parse_route signature parsed :
  shrincs_sf_parse signature = Some parsed -> shrincs_stateless_route signature = false.
Proof.
rewrite /shrincs_sf_parse /shrincs_stateless_route.
case: signature => [|indicator rest]; first discriminate.
case he: (indicator == uint U8 FXMSS_HEIGHT); first discriminate.
by [].
Qed.

Lemma shrincs_stateful_forge_couple q_s q_h candidate :
  ⊢ ⦃ fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_live (s0,s1) ⦄
    shrincs_route_forge_body false true candidate ≈
    code_link (shrincs_stateful_forge_body candidate)
      (G_forge_randomized shrincs_fxmss_sha256
        (shrincs_fxmss_resources_of q_s q_h) true)
  ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\
      (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
       shrincs_stateful_sim_done (s0,s1)) ⦄.
Proof.
rewrite /shrincs_route_forge_body /shrincs_prf_check_body
  /shrincs_stateful_forge_body /terminal_measure /shrincs_stateful_candidate.
rewrite code_link_bind.
cbn [code_link bind].
eapply r_get_remember_lhs with
  (pre := fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_live (s0,s1)) => full.
eapply r_get_remember_rhs => routed.
eapply (r_fact (isSome full = isSome routed)).
{ move=> s0 s1 [[[hi hl] hf] hr].
have hk := proj1 (proj1 (proj1 (proj1 (proj1 (proj1 hl))))).
rewrite /shrincs_stateful_sim_keys /rel_app /get_side in hk.
cbn [fst snd] in hk.
rewrite /rem_inv /get_side /= in hf hr.
rewrite hf hr in hk.
exact: (proj1 (shrincs_stateful_sim_state_flags _ _ _ _ _ _ _ hk)).
} move=> hsome.
case: full hsome => [[table [msgkey [pk [sp n]]]]|];
  case: routed => [[sl rpk]|] => hsome.
2,3: discriminate.
2: { cbn [obind code_link bind].
cbn [isSome assertD bind].
cbn [code_link].
eapply r_transL; first exact: r_fail_bind_rhs.
eapply r_transR; first exact: r_fail_bind_rhs.
exact: r_fail.
} cbn [getSome obind code_link bind fst snd].
eapply (r_fact (pk = rpk)).
{ move=> s0 s1 [[[hi hl] hf] hr].
have hk := proj1 (proj1 (proj1 (proj1 (proj1 (proj1 hl))))).
rewrite /shrincs_stateful_sim_keys /rel_app /get_side in hk.
cbn [fst snd] in hk.
rewrite /rem_inv /get_side /= in hf hr.
rewrite hf hr /shrincs_stateful_sim_state in hk.
case: (get_heap s1 shrincs_fxmss_st_loc) hk => [ist|] //.
case: ist => [[[pp partner] root] isp].
exact: (fun h => proj1 h).
} move=> <-.
eapply r_get_remember_lhs => done.
eapply r_get_remember_rhs => rdone.
eapply (r_fact (done = false /\ rdone = false)).
{ move=> s0 s1 [[[[[hi hl] hf] hr] hd] hrd].
have hflags := proj2 (proj1 (proj1 hl)).
rewrite /shrincs_stateful_sim_flags /rel_app /get_side in hflags.
cbn [fst snd] in hflags.
rewrite /rem_inv /get_side /= in hd hrd.
rewrite hd hrd in hflags.
exact (conj (proj1 hflags) (proj1 (proj2 hflags))).
} move=> [-> ->].
cbn [negb assertD code_link].
apply: r_put_lhs.
apply: r_put_rhs.
eapply r_get_remember_lhs => log.
eapply r_get_remember_rhs => rlog.
apply rpre_hypothesis_rule => s0 s1 [[H hlog] hrlog].
destruct H as [s1a [H E1]].
subst s1.
destruct H as [s0a [H E0]].
subst s0.
destruct H as [[[[[hinv hf] hr] hd] hrd]].
rename hinv into hi.
rename hf into hl.
rename hr into hf.
rename hd into hr.
rewrite /rem_inv /get_side /= in hf hr hlog hrlog.
rewrite get_set_heap_neq // in hlog hrlog.
have hk := proj1 (proj1 (proj1 (proj1 (proj1 (proj1 hl))))).
rewrite /shrincs_stateful_sim_keys /rel_app /get_side in hk.
cbn [fst snd] in hk.
rewrite hf hr /shrincs_stateful_sim_state in hk.
case hist: (get_heap s1a shrincs_fxmss_st_loc) hk => [ist|] hk; last contradiction.
case: ist hist hk => [[[pp partner] root] isp] hist hk.
destruct hk as [hpk [hsp [hn [hlegal [hpp [hroot [htable [hkeys hseeds]]]]]]]].
have hlogs := proj2 (proj1 (proj1 (proj1 (proj1 (proj1 hl))))).
rewrite /shrincs_stateful_sim_logs /rel_app /get_side in hlogs.
cbn [fst snd] in hlogs.
rewrite get_set_heap_neq // in hrlog.
rewrite hr hlog hrlog /shrincs_stateful_sim_partner in hlogs.
destruct hlogs as [helog [hsub hempty]].
subst rlog.
fold @bind.
fold @code_link.
cbn [code_link bind fst snd].
rewrite bind_ret /G_forge_randomized resolve_forge /shrincs_fxmss_forge_body.
cbn [bind].
rewrite -helog.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) =>
  t0 = set_heap s0a path_rom.ps_done_loc true /\
  t1 = set_heap s1a shrincs_stateful_done_loc true).
2: by move=> t0 t1.
eapply (r_get_rhs_known shrincs_fxmss_st_loc (Some ((pp,partner,root),isp))
 (fun '(t0,t1) => t0 = set_heap s0a path_rom.ps_done_loc true /\
  t1 = set_heap s1a shrincs_stateful_done_loc true)).
{ move=> t0 t1 [_ ->].
by rewrite get_set_heap_neq.
} cbn [isSome assertD getSome fst snd].
eapply (r_get_rhs_known shrincs_fxmss_done_loc false
 (fun '(t0,t1) => t0 = set_heap s0a path_rom.ps_done_loc true /\
  t1 = set_heap s1a shrincs_stateful_done_loc true)).
{ move=> t0 t1 [_ ->].
rewrite get_set_heap_neq //.
have hflags := proj2 (proj1 (proj1 hl)).
rewrite /shrincs_stateful_sim_flags /rel_app /get_side in hflags.
cbn [fst snd] in hflags.
exact: (proj2 (proj2 hflags)).
} cbn [negb assertD].
eapply r_put_rhs with (pre := fun '(t0,t1) =>
  t0 = set_heap s0a path_rom.ps_done_loc true /\
  t1 = set_heap s1a shrincs_stateful_done_loc true).
eapply rpre_weaken_rule with (pre := fun '(t0,t1) =>
  t0 = set_heap s0a path_rom.ps_done_loc true /\
  t1 = set_heap (set_heap s1a shrincs_stateful_done_loc true) shrincs_fxmss_done_loc true).
2: { move=> t0 t1 [t1a [[-> ->] ->]].
split; reflexivity.
} eapply (r_get_rhs_known shrincs_fxmss_log_loc (get_heap s1a shrincs_fxmss_log_loc)
 (fun '(t0,t1) => t0 = set_heap s0a path_rom.ps_done_loc true /\
  t1 = set_heap (set_heap s1a shrincs_stateful_done_loc true) shrincs_fxmss_done_loc true)).
{ move=> t0 t1 [_ ->].
by rewrite !get_set_heap_neq.
} eapply r_get_remember_rhs with
 (pre := fun '(t0,t1) => t0 = set_heap s0a path_rom.ps_done_loc true /\
  t1 = set_heap (set_heap s1a shrincs_stateful_done_loc true) shrincs_fxmss_done_loc true) => kt.
eapply r_get_remember_rhs => sd.
eapply r_get_remember_rhs => rt.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) =>
  (heap_ignore shrincs_stateful_sim_private (t0,t1) /\
   shrincs_stateful_sim_done (t0,t1)) /\ shrincs_stateful_sim_rom (t0,t1)).
2: { move=> t0 t1 [[[[-> ->] _] _] _].
split.
- split.
+ apply: heap_ignore_set_l; first
        by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
          /shrincs_prf_locations !domm_set !in_fset1U eqxx ?orbT.
do 2 (apply: heap_ignore_set_r; first
        by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
          /shrincs_stateful_locations /shrincs_fxmss_locs !domm_set !in_fset1U eqxx ?orbT).
exact hi.
+ rewrite /shrincs_stateful_sim_done /shrincs_stateful_sim_flags /rel_app /get_side.
cbn [fst snd].
repeat match goal with | |- context[get_heap (set_heap ?h ?l ?v) ?l'] => first [rewrite (get_set_heap_eq h l v) | rewrite (get_set_heap_neq h l v l' ltac:(reflexivity))] end.
by [].
- have hrom := proj2 (proj1 hl).
move: hrom.
rewrite /shrincs_stateful_sim_rom /rel_app /get_side.
cbn [fst snd].
by rewrite !get_set_heap_neq.
} rewrite /shrincs_fxmss_message_valid shrincs_fxmss_rom_embed_message_valid.
case hvalid: (fxmss_sf_message_valid candidate.1).
2: { cbn [andb bind].
apply: r_ret.
by move=> t0 t1 [hinv _].
} cbn [andb].
rewrite /fxmss_sf_verify_query.
case hparse: (shrincs_sf_parse candidate.2) => [[[[height random] index] fsig]|].
- have hroute := shrincs_stateful_parse_route candidate.2
    (height,random,index,fsig) hparse.
rewrite hroute.
cbn [isSome].
case hfresh: (candidate.1 \notin log).
+ rewrite hparse.
rewrite /path_rom.optional_lookup !bind_assoc.
cbn [bind andb].
rewrite /shrincs_fxmss_bound_message shrincs_fxmss_rom_embed_message_bound hpp hroot.
have hifresh := shrincs_stateful_log_fresh (slice pk 16 16) log
      (get_heap s1a shrincs_fxmss_log_loc) candidate.1 hsub hfresh.
rewrite hifresh.
set x := (random,((pp,root),((height,index),
      shrincs_sf_bound_message candidate.1.2 candidate.1.1 (slice pk 16 16)))) :
      shrincs_fxmss_hmsg_input.
have hx : fxmss_sf_hash_valid (shrincs_fxmss_rom_hash_encode x).
{ apply: shrincs_fxmss_rom_hash_encode_valid.
exact: shrincs_fxmss_rom_bound_message_valid hvalid.
} have hc := shrincs_stateful_terminal_rom_lookup (shrincs_fxmss_rom_hash_encode x) hx.
rewrite /shrincs_fxmss_rom_internal_query shrincs_fxmss_rom_hash_encodeK in hc.
 fold @bind.
rewrite bind_ret.
eapply r_bind with (mid := fun '(md0,t0) '(md1,t1) => md0 = md1 /\
      (heap_ignore shrincs_stateful_sim_private (t0,t1) /\
       shrincs_stateful_sim_done (t0,t1))).
* exact: hc.
* move=> md0 md1.
apply: r_ret.
move=> t0 t1 [<- hinv].
split; last exact hinv.
have hv := shrincs_fxmss_rom_internal_verify pk candidate.1 candidate.2 md0.
rewrite hvalid hparse hpp hroot in hv.
change (shrincs_sf_verify_with_digest candidate.1.2 candidate.2 candidate.1.1 pk md0 =
        shrincs_fxmss_verify shrincs_fxmss_sha256 pp root (height,index) fsig md0) in hv.
rewrite /shrincs_verify_finish hv.
by case: shrincs_fxmss_verify.
+ rewrite /path_rom.optional_lookup !bind_assoc.
cbn [shrincs_sf_parse bind].
fold @bind.
rewrite ?bind_ret.
lazymatch goal with |- ⊢ ⦃ _ ⦄ ?c ≈ _ ⦃ _ ⦄ =>
      have hzero : c =
        (md ← path_rom.shared_lookup (shrincs_rom_scheme false)
          (random,((slice pk 0 16,slice pk 32 16),
           ((BinInt.Z.to_nat (wunsigned height),BinInt.Z.to_nat (wunsigned index)),
             shrincs_sf_bound_message candidate.1.2 candidate.1.1 (slice pk 16 16)))) ;;
         ret false) end.
{ apply: bind_cong; first reflexivity.
apply: functional_extensionality => md.
by case: shrincs_verify_finish.
} rewrite hzero.
eapply rpre_weaken_rule; first exact: shrincs_stateful_terminal_lookup_discard.
by move=> t0 t1 [hinv _].
- rewrite /path_rom.optional_lookup.
cbn [isSome andb shrincs_sf_parse bind].
have hz : shrincs_verify_finish pk candidate.1 candidate.2 None &&
  (shrincs_stateless_route candidate.2 == false) = false.
{ rewrite /shrincs_verify_finish /shrincs_stateless_route.
case: candidate.2 => [|indicator rest]; first reflexivity.
case: (indicator == uint U8 FXMSS_HEIGHT); by rewrite ?andbF.
} rewrite andbAC hz.
case hfresh: (candidate.1 \notin log); cbn [bind shrincs_sf_parse].
all: apply: r_ret.
all: by move=> t0 t1 [hinv _].
Qed.
