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
