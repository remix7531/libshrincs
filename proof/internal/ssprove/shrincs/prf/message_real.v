(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.message_real

    The lazy shared message key agrees with the real PRF backend key. Every
    admitted signing attempt reserves a memo invocation, including repeats. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo
  games.prf_memo_state games.prf_memo_real games.prf_memo_coupling
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment
  prf.reduction prf.message_async.
From SSProve.Crypt Require Import Async.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_prf_msg_real_private : Locations :=
  [fmap shrincs_prf_msg_key_loc; lazy_loc 'unit;
    prf.prf_k_loc shrincs_khf_prf_msg; prf_memo_tab_loc shrincs_khf_prf_msg;
    prf.prf_qs_loc shrincs_khf_prf_msg; prf_memo_cnt_loc].

Definition shrincs_prf_msg_real_rel q_s slack (st : option shrincs_prf_state)
    (cached : option (bytes 16)) (primed : option unit) (key : option (bytes 16))
    (tab : chMap (kh_M shrincs_khf_prf_msg) (bytes 16))
    (qs : seq (kh_M shrincs_khf_prf_msg)) (cnt signed : nat) : Prop :=
  [/\ cached = key, prf_memo_log shrincs_khf_prf_msg tab qs cnt,
      cnt + slack <= signed, signed <= q_s &
    match cached with
    | None => [/\ tab = emptym, qs = [::], cnt = 0 &
        isSome st -> primed = Some tt]
    | Some k => prf_memo_eval shrincs_khf_prf_msg tab k
    end].

Definition shrincs_prf_msg_real_inv q_s slack : precond :=
  heap_ignore shrincs_prf_msg_real_private ⋊
    rel_app [:: (lhs, shrincs_prf_st_loc); (lhs, shrincs_prf_msg_key_loc);
      (lhs, lazy_loc 'unit); (rhs, prf.prf_k_loc shrincs_khf_prf_msg);
      (rhs, prf_memo_tab_loc shrincs_khf_prf_msg);
      (rhs, prf.prf_qs_loc shrincs_khf_prf_msg); (rhs, prf_memo_cnt_loc);
      (lhs, path_rom.ps_scnt_loc)] (shrincs_prf_msg_real_rel q_s slack).

Lemma shrincs_prf_msg_real_inv_put q_s slack (l : Location) (v : l) :
  l.1 \notin [:: shrincs_prf_st_loc.1; shrincs_prf_msg_key_loc.1;
    (lazy_loc 'unit).1; (prf.prf_k_loc shrincs_khf_prf_msg).1;
    (prf_memo_tab_loc shrincs_khf_prf_msg).1;
    (prf.prf_qs_loc shrincs_khf_prf_msg).1; prf_memo_cnt_loc.1;
    path_rom.ps_scnt_loc.1] ->
  put_pre_cond l v (shrincs_prf_msg_real_inv q_s slack).
Proof.
move=> hl.
rewrite /shrincs_prf_msg_real_inv.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
apply: put_pre_cond_rel_app.
by move: hl; rewrite /= !in_cons !orbF.
Qed.

Lemma shrincs_prf_msg_real_inv_ready q_s s0 s1 :
  shrincs_prf_msg_real_inv q_s 1 (s0,s1) ->
  shrincs_prf_msg_real_inv q_s 0 (s0,s1).
Proof.
move=> [hi hr]; split; first exact: hi.
cbv beta iota delta [rel_app get_side fst snd] in hr |- *.
case: hr => he hl hb hq hk; split=> //.
rewrite addn0.
apply: leq_trans _ hb.
exact: leq_addr.
Qed.

(* Preserve typed heap observations while rewriting their update laws. *)
Local Opaque get_heap set_heap.

Lemma shrincs_prf_msg_real_inv_charge q_s count s0 s1 :
  shrincs_prf_msg_real_inv q_s 0 (s0,s1) ->
  get_heap s0 path_rom.ps_scnt_loc = count -> count < q_s ->
  shrincs_prf_msg_real_inv q_s 1
    (set_heap s0 path_rom.ps_scnt_loc count.+1,
     set_heap s1 path_rom.ps_scnt_loc count.+1).
Proof.
move=> [hi hr] hs hb; split; first exact: put_pre_cond_heap_ignore hi.
cbv beta iota delta [rel_app get_side fst snd] in hr |- *.
rewrite get_set_heap_eq !get_set_heap_neq //.
case: hr => he hl hc hq hk; split=> //.
by rewrite addn1 ltnS; move: hc; rewrite addn0 hs.
Qed.

Lemma shrincs_prf_msg_real_inv_update q_s slack st st' s0 s1 :
  shrincs_prf_msg_real_inv q_s slack (s0,s1) ->
  get_heap s0 shrincs_prf_st_loc = Some st ->
  shrincs_prf_msg_real_inv q_s slack
    (set_heap s0 shrincs_prf_st_loc (Some st'),
     set_heap s1 shrincs_prf_st_loc (Some st')).
Proof.
move=> [hi hr] hs; split; first exact: put_pre_cond_heap_ignore hi.
cbv beta iota delta [rel_app get_side fst snd] in hr |- *.
rewrite get_set_heap_eq !get_set_heap_neq //.
case: hr => he hl hb hq hk; split=> //.
case ek: (get_heap s0 shrincs_prf_msg_key_loc) hk => [k|] hk; first exact hk.
case: hk => ht hqs hc hp; split=> //.
move=> _. apply hp. by rewrite hs.
Qed.

Lemma shrincs_prf_msg_real_inv_gen q_s (st : shrincs_prf_state) s0 s1 :
  shrincs_prf_msg_real_inv q_s 0 (s0,s1) ->
  shrincs_prf_msg_real_inv q_s 0
    (set_heap (set_heap s0 (lazy_loc 'unit) (Some tt)) shrincs_prf_st_loc (Some st),
     set_heap s1 shrincs_prf_st_loc (Some st)).
Proof.
move=> [hi hr]; split.
- apply: put_pre_cond_heap_ignore.
  apply: heap_ignore_set_l hi.
  by rewrite /shrincs_prf_msg_real_private !domm_set !in_fset1U /=.
- cbv beta iota delta [rel_app get_side fst snd] in hr |- *.
  rewrite -> (get_set_heap_neq _ shrincs_prf_st_loc _ (lazy_loc 'unit) ltac:(reflexivity)).
  rewrite !get_set_heap_eq !get_set_heap_neq //.
  case: hr => he hl hb hq hk; split=> //.
  case ek: (get_heap s0 shrincs_prf_msg_key_loc) hk => [k|] hk; first exact hk.
  by case: hk => ht hqs hc hp; split.
Qed.

Lemma shrincs_prf_msg_real_inv_hit q_s k s0 s1 :
  shrincs_prf_msg_real_inv q_s 1 (s0,s1) ->
  get_heap s0 shrincs_prf_msg_key_loc = Some k ->
  shrincs_prf_msg_real_inv q_s 0
    (s0, set_heap s1 prf_memo_cnt_loc (get_heap s1 prf_memo_cnt_loc).+1).
Proof.
move=> [hi hr] hk; split.
- apply: heap_ignore_set_r hi.
  by rewrite /shrincs_prf_msg_real_private !domm_set !in_fset1U /=.
- cbv beta iota delta [rel_app get_side fst snd] in hr |- *.
  rewrite get_set_heap_eq !get_set_heap_neq //.
  rewrite /shrincs_prf_msg_real_rel hk in hr *.
  case: hr => he hl hb hq hv; split=> //.
  + exact: prf_memo_log_hit hl.
  + by rewrite addn0; move: hb; rewrite addn1.
Qed.

Lemma shrincs_prf_msg_real_inv_insert q_s k m s0 s1 :
  shrincs_prf_msg_real_inv q_s 1 (s0,s1) ->
  get_heap s0 shrincs_prf_msg_key_loc = Some k ->
  shrincs_prf_msg_real_inv q_s 0
    (s0, set_heap
      (set_heap (set_heap s1 prf_memo_cnt_loc (get_heap s1 prf_memo_cnt_loc).+1)
        (prf.prf_qs_loc shrincs_khf_prf_msg)
        (rcons (get_heap s1 (prf.prf_qs_loc shrincs_khf_prf_msg)) m))
      (prf_memo_tab_loc shrincs_khf_prf_msg)
      (setm (get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg)) m
        (kh_eval shrincs_khf_prf_msg k m))).
Proof.
move=> [hi hr] hk; split.
- do 3 (apply: heap_ignore_set_r;
    first by rewrite /shrincs_prf_msg_real_private !domm_set !in_fset1U /=).
  exact: hi.
- cbv beta iota delta [rel_app get_side fst snd] in hr |- *.
  rewrite -> (get_set_heap_neq _ (prf_memo_tab_loc shrincs_khf_prf_msg) _
    (prf.prf_qs_loc shrincs_khf_prf_msg) ltac:(reflexivity)).
  rewrite -> (get_set_heap_neq _ (prf_memo_tab_loc shrincs_khf_prf_msg) _
    prf_memo_cnt_loc ltac:(reflexivity)).
  rewrite -> (get_set_heap_neq _ (prf.prf_qs_loc shrincs_khf_prf_msg) _
    prf_memo_cnt_loc ltac:(reflexivity)).
  rewrite !get_set_heap_eq !get_set_heap_neq //.
  rewrite /shrincs_prf_msg_real_rel hk in hr *.
  case: hr => he hl hb hq hv; split=> //.
  + exact: prf_memo_log_set hl.
  + by rewrite addn0; move: hb; rewrite addn1.
  + exact: prf_memo_eval_set hv.
Qed.

Lemma shrincs_prf_msg_real_inv_first q_s k m s0 s1 :
  shrincs_prf_msg_real_inv q_s 1 (s0,s1) ->
  get_heap s0 shrincs_prf_msg_key_loc = None ->
  shrincs_prf_msg_real_inv q_s 0
    (set_heap (set_heap s0 (lazy_loc 'unit) None) shrincs_prf_msg_key_loc (Some k),
     set_heap (set_heap (set_heap (set_heap s1 prf_memo_cnt_loc 1)
       (prf.prf_qs_loc shrincs_khf_prf_msg) [:: m])
       (prf.prf_k_loc shrincs_khf_prf_msg) (Some k))
       (prf_memo_tab_loc shrincs_khf_prf_msg)
       (setm emptym m (kh_eval shrincs_khf_prf_msg k m))).
Proof.
move=> [hi hr] hk; split.
- do 2 (apply: heap_ignore_set_l;
    first by rewrite /shrincs_prf_msg_real_private !domm_set !in_fset1U /=).
  do 4 (apply: heap_ignore_set_r;
    first by rewrite /shrincs_prf_msg_real_private !domm_set !in_fset1U /=).
  exact: hi.
- cbv beta iota delta [rel_app get_side fst snd] in hr |- *.
  repeat match goal with |- context [get_heap (set_heap ?h ?l ?v) ?r] =>
    first [rewrite -> (get_set_heap_eq h l v) |
      rewrite -> (get_set_heap_neq h l v r ltac:(reflexivity))] end.
  rewrite /shrincs_prf_msg_real_rel hk in hr.
  case: hr => he hl hb hq [ht hqs hc hp]; split=> //.
  + rewrite ht hqs hc in hl. exact: prf_memo_log_set hl.
  + by move: hb; rewrite hc add0n.
  + exact: prf_memo_eval_set (prf_memo_eval_empty shrincs_khf_prf_msg k).
Qed.

Lemma r_shrincs_prf_randomizer_real q_s m :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_real_inv q_s 1 (s0,s1) /\
      isSome (get_heap s0 shrincs_prf_st_loc) ⦄
    code_link (shrincs_prf_msg_async_randomizer (zeros 16) m)
      (LAZY (fun _ : unit => dBytes 16))
    ≈ code_link (code_link (message.shrincs_prf_msg_query m)
        (R_prf_memo shrincs_khf_prf_msg q_s))
        (prf.PRF_game shrincs_khf_prf_msg q_s true)
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_real_inv q_s 0 (s0,s1) ⦄.
Proof.
apply rpre_hypothesis_rule => s0 s1 [hi hs].
have [hh hr] := hi.
cbv beta iota delta [rel_app get_side fst snd] in hr.
case: hr => he hl hc hq hk.
have hb : get_heap s1 prf_memo_cnt_loc < q_s.
{ apply: leq_trans _ hq. by move: hc; rewrite addn1. }
rewrite /message.shrincs_prf_msg_query.
cbn [code_link bind].
rewrite bind_ret.
rewrite /shrincs_prf_msg_async_randomizer.
cbn [code_link bind].
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1); last by [].
eapply (@r_get_remember_lhs _ _ shrincs_prf_msg_key_loc _ _
  (fun '(t0,t1) => t0=s0 /\ t1=s1) _) => ko.
eapply (r_fact (ko = get_heap s0 shrincs_prf_msg_key_loc)).
{ move=> t0 t1 [[h0 h1] hk']; subst t0. exact: esym hk'. }
move=> ->.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1);
  last by move=> t0 t1 [h _].
case ek: (get_heap s0 shrincs_prf_msg_key_loc) hk => [k|] hk.
- cbn [code_link bind].
  have hkey : get_heap s1 (prf.prf_k_loc shrincs_khf_prf_msg) = Some k by rewrite -he ek.
  case hm: (getm (get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg)) m) => [y|].
  + eapply r_pr_code_rhs with (c1' :=
      #put prf_memo_cnt_loc := (get_heap s1 prf_memo_cnt_loc).+1 ;;
      ret (kh_eval shrincs_khf_prf_msg k m)).
    { move=> t0 t1 [_ h1]; subst t1.
      rewrite Pr_code_put Pr_code_ret.
      exact: prf_memo_link_real_hit erefl hb hk hm. }
    apply (@r_put_rhs (bytes 16) (bytes 16) prf_memo_cnt_loc
      (get_heap s1 prf_memo_cnt_loc).+1 _ _ (fun '(t0,t1) => t0=s0 /\ t1=s1)).
    apply r_ret.
    move=> t0 t1 [u [[-> ->] ->]]; split; first reflexivity.
    exact: shrincs_prf_msg_real_inv_hit hi ek.
  + eapply r_pr_code_rhs with (c1' :=
      #put prf_memo_cnt_loc := (get_heap s1 prf_memo_cnt_loc).+1 ;;
      #put (prf.prf_qs_loc shrincs_khf_prf_msg) :=
        rcons (get_heap s1 (prf.prf_qs_loc shrincs_khf_prf_msg)) m ;;
      #put (prf_memo_tab_loc shrincs_khf_prf_msg) :=
        setm (get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg)) m
          (kh_eval shrincs_khf_prf_msg k m) ;;
      ret (kh_eval shrincs_khf_prf_msg k m)).
    { move=> t0 t1 [_ h1]; subst t1.
      rewrite !Pr_code_put Pr_code_ret.
      exact: prf_memo_link_real_miss erefl erefl erefl hkey hl hb hm. }
    apply (@r_put_rhs (bytes 16) (bytes 16) prf_memo_cnt_loc
      (get_heap s1 prf_memo_cnt_loc).+1 _ _ (fun '(t0,t1) => t0=s0 /\ t1=s1)).
    do 2 apply r_put_rhs.
    apply r_ret.
    move=> t0 t1 h.
    do 3 (let t := fresh "t" in case: h => t [h ->]).
    case: h => h0 h1; subst.
    split; first reflexivity.
    exact: shrincs_prf_msg_real_inv_insert hi ek.
- case: hk => ht hqs hcnt hp.
  have hkey : get_heap s1 (prf.prf_k_loc shrincs_khf_prf_msg) = None by rewrite -he ek.
  eapply r_pr_code_rhs with (c1' :=
    #put prf_memo_cnt_loc := 1 ;;
    #put (prf.prf_qs_loc shrincs_khf_prf_msg) := [:: m] ;;
    k ← dBytes 16 ;;
    #put (prf.prf_k_loc shrincs_khf_prf_msg) := Some k ;;
    #put (prf_memo_tab_loc shrincs_khf_prf_msg) :=
      setm emptym m (kh_eval shrincs_khf_prf_msg k m) ;;
    ret (kh_eval shrincs_khf_prf_msg k m)).
  { move=> t0 t1 [_ h1]; subst t1.
    rewrite (@prf_memo_link_miss shrincs_khf_prf_msg q_s true m s1
      emptym [::] 0 hcnt ht hqs).
    - by rewrite -ht -hqs -hcnt.
    - by rewrite -hcnt.
    - by rewrite emptymE.
    - rewrite /prf_memo_response !Pr_code_put /= Pr_code_get.
      rewrite -> (get_set_heap_neq _ (prf.prf_qs_loc shrincs_khf_prf_msg) _
        (prf.prf_k_loc shrincs_khf_prf_msg) ltac:(reflexivity)).
      rewrite -> (get_set_heap_neq _ prf_memo_cnt_loc _
        (prf.prf_k_loc shrincs_khf_prf_msg) ltac:(reflexivity)).
      rewrite hkey. reflexivity. }
  cbn [code_link bind].
  rewrite /LAZY /resolve /= coerce_kleisliE.
  cbn [bind].
  eapply (@r_get_remember_lhs _ _ (lazy_loc 'unit) _ _
    (fun '(t0,t1) => t0=s0 /\ t1=s1) _) => flag.
  eapply (r_fact (flag = Some tt)).
  { move=> t0 t1 [[h0 h1] hf]; subst t0.
    change (get_heap s0 (lazy_loc 'unit) = flag) in hf.
    by rewrite -hf; apply hp. }
  move=> ->.
  cbn [bind assertD getSome].
  eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1);
    last by move=> t0 t1 [h _].
  lazymatch goal with |- ⊢ ⦃ ?pre ⦄ ?c0 ≈ ?c1 ⦃ ?post ⦄ =>
    change (⊢ ⦃ pre ⦄ (#put (lazy_loc 'unit) := None ;;
      k ← dBytes 16 ;; #put shrincs_prf_msg_key_loc := Some k ;;
      ret (kh_eval shrincs_khf_prf_msg k m)) ≈ c1 ⦃ post ⦄) end.
  apply (@r_put_lhs (bytes 16) (bytes 16) (lazy_loc 'unit) None _ _
    (fun '(t0,t1) => t0=s0 /\ t1=s1)).
  do 2 apply r_put_rhs.
  lazymatch goal with |- ⊢ ⦃ ?pre ⦄ ?c0 ≈ ?c1 ⦃ ?post ⦄ =>
    change (⊢ ⦃ pre ⦄ c0 ≈ (k ← dBytes 16 ;;
      #put (prf.prf_k_loc shrincs_khf_prf_msg) := Some k ;;
      #put (prf_memo_tab_loc shrincs_khf_prf_msg) :=
        setm emptym m (kh_eval shrincs_khf_prf_msg k m) ;;
      ret (kh_eval shrincs_khf_prf_msg k m)) ⦃ post ⦄) end.
  eapply r_scheme_bind; first exact: prog_valid.
  move=> k.
  apply r_put_lhs.
  do 2 apply r_put_rhs.
  apply r_ret.
  move=> t0 t1 h.
  do 6 (let t := fresh "t" in case: h => t [h ->]).
  case: h => h0 h1; subst.
  split; first reflexivity.
  exact: shrincs_prf_msg_real_inv_first hi ek.
Qed.

Lemma shrincs_prf_msg_prime_lazy :
  code_link shrincs_prf_msg_prime (LAZY (fun _ : unit => dBytes 16)) =
  (#put (lazy_loc 'unit) := Some tt ;; ret (zeros 16)).
Proof.
rewrite /shrincs_prf_msg_prime /LAZY /resolve /=.
rewrite /resolve /= coerce_kleisliE.
reflexivity.
Qed.

Lemma r_shrincs_prf_msg_real_gen
    (keys : bytes 16 -> shrincs_setup -> raw_code shrincs_prf_key_table)
    (vk : forall pp sp, ValidCode emptym [interface] (keys pp sp)) q_s sp :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_real_inv q_s 0 (s0,s1) ⦄
    code_link (shrincs_prf_gen_body keys shrincs_prf_msg_prime sp)
      (LAZY (fun _ : unit => dBytes 16))
    ≈ code_link (code_link (shrincs_prf_gen_body keys (ret (zeros 16)) sp)
        (R_prf_memo shrincs_khf_prf_msg q_s))
        (prf.PRF_game shrincs_khf_prf_msg q_s true)
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_real_inv q_s 0 (s0,s1) ⦄.
Proof.
have vk' pp sp' : ValidCode shrincs_prf_locations [interface] (keys pp sp') :=
  valid_scheme _ _ _ _ (vk pp sp').
have vc : ValidCode shrincs_prf_locations [interface]
    (shrincs_prf_gen_body keys (ret (zeros 16)) sp).
{ rewrite /shrincs_prf_gen_body. ssprove_valid. }
rewrite !(code_link_scheme _ _ _ _ vc).
rewrite /shrincs_prf_gen_body.
cbn [code_link bind].
fold @code_link.
rewrite code_link_assertD.
eapply r_assertD; first by [].
move=> hv _.
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get shrincs_prf_st_loc));
  first apply cmd_get_preserve_pre.
{ move=> s0 s1 [hi hr]. exact: hi shrincs_prf_st_loc (ltac:(fmap_solve)). }
move=> sto.
fold @code_link.
rewrite code_link_assertD.
eapply r_assertD; first by [].
move=> hsto _.
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get path_rom.ps_done_loc));
  first apply cmd_get_preserve_pre.
{ move=> s0 s1 [hi hr]. exact: hi path_rom.ps_done_loc (ltac:(fmap_solve)). }
move=> done.
fold @code_link.
rewrite code_link_assertD.
eapply r_assertD; first by [].
move=> hd _.
rewrite code_link_bind (code_link_scheme _ _ _ _ (prog_valid (dBytes 16))).
eapply r_scheme_bind; first exact: prog_valid.
move=> pp.
rewrite code_link_bind (code_link_scheme _ _ _ _ (vk pp sp)).
eapply r_scheme_bind; first exact: vk.
move=> table.
rewrite code_link_bind shrincs_prf_msg_prime_lazy.
cbn [bind].
apply r_put_lhs.
case hp: (model.shrincs_prf_public_key pp sp.1 sp.2 table) => [pk|].
- cbn [code_link].
  apply r_put_lhs. apply r_put_rhs. apply r_ret.
  move=> s0 s1 [u [[v [[w [hi ->]] ->]] ->]].
  split; first reflexivity.
  exact: shrincs_prf_msg_real_inv_gen hi.
- cbn [code_link]. apply r_fail.
Qed.

Definition shrincs_prf_msg_real_common_locations : Locations :=
  [fmap path_rom.ps_done_loc; path_rom.ps_hcnt_loc;
    shrincs_prf_log_loc; shrincs_prf_rom_loc].

Lemma r_shrincs_prf_msg_real_common q_s slack {T : choiceType} (c : raw_code T) p0 p1 p2 :
  ValidCode shrincs_prf_msg_real_common_locations [interface] c ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_real_inv q_s slack (s0,s1) ⦄
    code_link c p0 ≈ code_link (code_link c p1) p2
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_real_inv q_s slack (s0,s1) ⦄.
Proof.
move=> vc.
rewrite !(code_link_scheme _ _ _ _ vc).
apply: (r_reflexivity_alt (shrincs_prf_msg_real_inv q_s slack) _ vc).
- move=> l hl s0 s1 [hi hr]. apply: hi. by fmap_invert hl; fmap_solve.
- move=> l v hl. apply: shrincs_prf_msg_real_inv_put. by fmap_invert hl.
Qed.

Lemma r_shrincs_prf_msg_real_sign hedged q_s request :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_real_inv q_s 0 (s0,s1) ⦄
    code_link (shrincs_prf_sign_body shrincs_prf_msg_async_randomizer hedged q_s request)
      (LAZY (fun _ : unit => dBytes 16))
    ≈ code_link (code_link
        (shrincs_prf_sign_body (fun _ => message.shrincs_prf_msg_query) hedged q_s request)
        (R_prf_memo shrincs_khf_prf_msg q_s))
        (prf.PRF_game shrincs_khf_prf_msg q_s true)
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_real_inv q_s 0 (s0,s1) ⦄.
Proof.
rewrite /shrincs_prf_sign_body.
cbn [code_link bind].
eapply (@r_get_remember_lhs _ _ shrincs_prf_st_loc _ _ (shrincs_prf_msg_real_inv q_s 0) _) => sto.
eapply (r_get_rhs_known shrincs_prf_st_loc sto).
{ move=> s0 s1 [[hi hr] hs].
  have he := hi shrincs_prf_st_loc (ltac:(fmap_solve)).
  change (get_heap s0 shrincs_prf_st_loc = sto) in hs.
  by rewrite -he hs. }
fold @code_link.
rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hsto hsto'.
case: sto hsto hsto' => [st|] hsto hsto'; last discriminate.
eapply r_get_remember_lhs => done.
eapply (r_get_rhs_known path_rom.ps_done_loc done).
{ move=> s0 s1 [[[hi hr] hs] hd].
  have he := hi path_rom.ps_done_loc (ltac:(fmap_solve)).
  change (get_heap s0 path_rom.ps_done_loc = done) in hd.
  by rewrite -he hd. }
fold @code_link.
rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hd _.
eapply r_get_remember_lhs => count.
eapply (r_get_rhs_known path_rom.ps_scnt_loc count).
{ move=> s0 s1 [[[[hi hr] hs] hd'] hc].
  have he := hi path_rom.ps_scnt_loc (ltac:(fmap_solve)).
  change (get_heap s0 path_rom.ps_scnt_loc = count) in hc.
  by rewrite -he hc. }
fold @code_link.
rewrite !code_link_assertD.
eapply r_assertD; first by [].
move=> hb _.
apply r_put_lhs. apply r_put_rhs.
set signrel := shrincs_prf_msg_real_inv q_s 1 ⋊ rem_lhs shrincs_prf_st_loc (Some st).
eapply rpre_weaken_rule with (pre := fun '(s0,s1) => signrel (s0,s1)); last first.
{ move=> s0 s1 [u [[v [h ->]] ->]].
  case: h => [[[hi hs] hd'] hc].
  split; first exact: shrincs_prf_msg_real_inv_charge hi hc hb.
  change (get_heap (set_heap v path_rom.ps_scnt_loc count.+1) shrincs_prf_st_loc = Some st).
  by rewrite get_set_heap_neq //. }
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get shrincs_prf_log_loc)); first apply cmd_get_preserve_pre.
{ move=> s0 s1 [[hi hr] hs]. exact: hi shrincs_prf_log_loc (ltac:(fmap_solve)). }
move=> log.
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _)
  (cmd_put shrincs_prf_log_loc (request.1 :: log))); first apply cmd_put_preserve_pre.
{ apply: put_pre_cond_conj.
  - apply: shrincs_prf_msg_real_inv_put. by [].
  - apply: put_pre_cond_rem. by []. }
move=> [].
case hm: (fxmss_sf_message_valid request.1); last first.
{ cbn [code_link]. apply r_ret.
  move=> s0 s1 [hi hs]; split; first reflexivity.
  exact: shrincs_prf_msg_real_inv_ready hi. }
rewrite /signrel; clear signrel.
case: st hsto hsto' => [table [kp [pk [sp next]]]] hsto hsto'.
rewrite /getSome.
cbn [fst snd].
case hp: request.2.
- fold @code_link.
  rewrite !code_link_bind !(code_link_scheme _ _ _ _
    (prog_valid (message.shrincs_prf_msg_randomness hedged (slice pk 0 16)))).
  eapply r_scheme_bind; first exact: prog_valid.
  move=> random.
  rewrite !code_link_bind.
  eapply r_bind with (mid := fun '(y0,s0) '(y1,s1) =>
    y0=y1 /\ shrincs_prf_msg_real_inv q_s 0 (s0,s1)).
  + rewrite bind_ret.
    eapply rpre_weaken_rule with (pre := fun '(s0,s1) =>
      shrincs_prf_msg_real_inv q_s 1 (s0,s1) /\ isSome (get_heap s0 shrincs_prf_st_loc)).
    * have h := r_shrincs_prf_randomizer_real q_s
        (inputs.shrincs_slh_prf_msg_input random
          (shrincs_sf_bound_message request.1.2 request.1.1 (slice pk 32 16))).
      rewrite /message.shrincs_prf_msg_query in h.
      cbn [code_link bind] in h.
      rewrite bind_ret in h. exact h.
    * move=> s0 s1 [hi hs]; split; first exact hi.
      change (get_heap s0 shrincs_prf_st_loc = Some (table,(kp,(pk,(sp,next))))) in hs.
      by rewrite hs.
  + move=> y0 y1. cbn [code_link]. apply r_ret.
    by move=> s0 s1 [-> hi]; split.
- fold @code_link.
  case ha: (shape.shrincs_fxmss_select_leaf sp.1 sp.2 next) => [a|]; last first.
  { cbn [code_link]. apply r_ret.
    move=> s0 s1 [hi hs]; split; first reflexivity.
    exact: shrincs_prf_msg_real_inv_ready hi. }
  cbn [code_link bind].
  apply r_put_lhs. apply r_put_rhs.
  eapply rpre_weaken_rule with (pre := fun '(s0,s1) =>
    shrincs_prf_msg_real_inv q_s 1 (s0,s1) /\ isSome (get_heap s0 shrincs_prf_st_loc));
    last first.
  { move=> s0 s1 [u [[v [[hi hs] ->]] ->]]; split.
    - exact: shrincs_prf_msg_real_inv_update hi hs.
    - by rewrite get_set_heap_eq. }
  fold @code_link.
  rewrite !code_link_bind.
  eapply r_bind with (mid := fun '(y0,s0) '(y1,s1) =>
    y0=y1 /\ shrincs_prf_msg_real_inv q_s 0 (s0,s1)).
  + rewrite bind_ret.
    have h := r_shrincs_prf_randomizer_real q_s
      (inputs.shrincs_fxmss_prf_msg_input (slice pk 0 16) a
        (shrincs_sf_bound_message request.1.2 request.1.1 (slice pk 16 16))).
    rewrite /message.shrincs_prf_msg_query in h.
    cbn [code_link bind] in h.
    rewrite bind_ret in h. exact h.
  + move=> y0 y1.
    apply rpre_hypothesis_rule => s0 s1 [he hi].
    subst y0.
    eapply rpre_weaken_rule with (pre := fun '(t0,t1) => shrincs_prf_msg_real_inv q_s 0 (t0,t1));
      last by move=> t0 t1 [/= -> ->].
    apply: r_shrincs_prf_msg_real_common.
    unfold path_rom.shared_lookup. ssprove_valid.
Qed.

Lemma r_shrincs_prf_msg_real_forge q_s bit candidate :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_real_inv q_s 0 (s0,s1) ⦄
    code_link (shrincs_prf_forge_body bit candidate) (LAZY (fun _ : unit => dBytes 16))
    ≈ code_link (code_link (shrincs_prf_forge_body bit candidate)
        (R_prf_memo shrincs_khf_prf_msg q_s))
        (prf.PRF_game shrincs_khf_prf_msg q_s true)
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_real_inv q_s 0 (s0,s1) ⦄.
Proof.
rewrite /shrincs_prf_forge_body /shrincs_prf_check_body.
cbn [bind code_link].
eapply (@r_get_remember_lhs _ _ shrincs_prf_st_loc _ _ (shrincs_prf_msg_real_inv q_s 0) _) => sto.
eapply (r_get_rhs_known shrincs_prf_st_loc sto).
{ move=> s0 s1 [[hi hr] hs].
  have he := hi shrincs_prf_st_loc (ltac:(fmap_solve)).
  change (get_heap s0 shrincs_prf_st_loc = sto) in hs.
  by rewrite -he hs. }
fold @code_link.
rewrite !code_link_bind.
eapply r_bind with (mid := fun '(y0,s0) '(y1,s1) =>
  y0=y1 /\ shrincs_prf_msg_real_inv q_s 0 (s0,s1)).
- rewrite !code_link_assertD.
  eapply r_assertD; first by [].
  move=> hsto hsto'.
  case: sto hsto hsto' => [st|] hsto hsto'; last discriminate.
  eapply rpre_weaken_rule with (pre := fun '(s0,s1) => shrincs_prf_msg_real_inv q_s 0 (s0,s1));
    last by move=> s0 s1 [hi _].
  apply: r_shrincs_prf_msg_real_common.
  unfold path_rom.optional_lookup, path_rom.shared_lookup. ssprove_valid.
- move=> y0 y1. cbn [code_link]. apply r_ret.
  by move=> s0 s1 [-> hi]; split.
Qed.

Lemma shrincs_prf_msg_real_inv_invariant hedged q_s q_h bit :
  Invariant
    (unionm (loc (shrincs_R_prf_msg_async hedged q_s q_h bit))
      (loc (LAZY (fun _ : unit => dBytes 16))))
    (unionm (loc (shrincs_R_prf_msg_memo hedged q_s q_h bit))
      (unionm (loc (R_prf_memo shrincs_khf_prf_msg q_s))
        (loc (prf.PRF_game shrincs_khf_prf_msg q_s true))))
    (shrincs_prf_msg_real_inv q_s 0).
Proof.
rewrite /shrincs_prf_msg_real_inv.
change (Invariant
  (unionm shrincs_prf_msg_async_locations [fmap lazy_loc 'unit])
  (unionm shrincs_prf_locations
    (unionm [fmap prf_memo_tab_loc shrincs_khf_prf_msg; prf_memo_cnt_loc]
      [fmap prf.prf_k_loc shrincs_khf_prf_msg; prf.prf_qs_loc shrincs_khf_prf_msg]))
  (heap_ignore shrincs_prf_msg_real_private ⋊ rel_app
    [:: (lhs, shrincs_prf_st_loc); (lhs, shrincs_prf_msg_key_loc);
        (lhs, lazy_loc 'unit); (rhs, prf.prf_k_loc shrincs_khf_prf_msg);
        (rhs, prf_memo_tab_loc shrincs_khf_prf_msg);
        (rhs, prf.prf_qs_loc shrincs_khf_prf_msg);
        (rhs, prf_memo_cnt_loc); (lhs, path_rom.ps_scnt_loc)]
    (shrincs_prf_msg_real_rel q_s 0))).
apply Invariant_inv_conj.
- apply Invariant_heap_ignore.
  rewrite /shrincs_prf_msg_real_private /shrincs_prf_msg_async_locations
    /shrincs_prf_locations -fhas_fsubmap.
  move=> kv hk. fmap_invert hk; reflexivity.
- apply SemiInvariant_relApp.
  + cbn [rel_in fst snd]. repeat split; reflexivity.
  + rewrite /rel_empty /shrincs_prf_msg_real_rel /=. split=> //.
Qed.

Lemma shrincs_R_prf_msg_lazy_real hedged q_s q_h bit :
  perfect shrincs_prf_interface
    (shrincs_R_prf_msg_async hedged q_s q_h bit ∘
      LAZY (fun _ : unit => dBytes 16))
    (shrincs_R_prf_msg hedged q_s q_h bit ∘
      prf.PRF_game shrincs_khf_prf_msg q_s true).
Proof.
rewrite /shrincs_R_prf_msg. ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (shrincs_prf_msg_real_inv q_s 0)).
- change (Invariant
    (unionm (loc (shrincs_R_prf_msg_async hedged q_s q_h bit))
      (loc (LAZY (fun _ : unit => dBytes 16))))
    (unionm (unionm (loc (shrincs_R_prf_msg_memo hedged q_s q_h bit))
      (loc (R_prf_memo shrincs_khf_prf_msg q_s)))
        (loc (prf.PRF_game shrincs_khf_prf_msg q_s true)))
    (shrincs_prf_msg_real_inv q_s 0)).
  rewrite -unionmA. exact: shrincs_prf_msg_real_inv_invariant.
- intros id S T arg has. fmap_invert has.
  + rewrite !resolve_link /shrincs_R_prf_msg_memo shrincs_R_prf_msg_async_gen shrincs_prf_resolve_gen.
    exact: (r_shrincs_prf_msg_real_gen shrincs_prf_uniform_keys
      (shrincs_prf_uniform_keys_valid emptym [interface])).
  + rewrite !resolve_link /shrincs_R_prf_msg_memo shrincs_R_prf_msg_async_sign shrincs_prf_resolve_sign.
    exact: r_shrincs_prf_msg_real_sign.
  + rewrite !resolve_link /shrincs_R_prf_msg_memo shrincs_R_prf_msg_async_hash shrincs_prf_resolve_hash.
    apply: r_shrincs_prf_msg_real_common.
    unfold path_rom.hash_body, path_rom.shared_lookup. ssprove_valid.
  + rewrite !resolve_link /shrincs_R_prf_msg_memo shrincs_R_prf_msg_async_forge shrincs_prf_resolve_forge.
    exact: r_shrincs_prf_msg_real_forge.
Qed.

Lemma shrincs_R_prf_msg_real hedged q_s q_h bit :
  perfect shrincs_prf_interface (shrincs_sampledkey_game hedged q_s q_h bit)
    (shrincs_R_prf_msg hedged q_s q_h bit ∘
      prf.PRF_game shrincs_khf_prf_msg q_s true).
Proof.
eapply perfect_trans; first exact: shrincs_R_prf_msg_lazy.
exact: shrincs_R_prf_msg_lazy_real.
Qed.
