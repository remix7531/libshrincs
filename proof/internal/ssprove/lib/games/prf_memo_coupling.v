(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.prf_memo_coupling

    Fresh distinct-input memo queries couple to independent ideal samples.
    The relation records the query history and all-call counter. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo
  games.prf_memo_state games.prf_memo_real games.prf_derive toolkit.relational_rules
  toolkit.sample_seq toolkit.probability.
From mathcomp Require Import reals distr realsum.
From Shrincs Require Import games.
Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Memo.
Context (K : khf) (L : Locations).

Definition prf_memo_rel (qs : seq (kh_M K)) (cnt : nat) : precond :=
  heap_ignore L ⋊ rel_app
    [:: (rhs, prf_memo_tab_loc K); (rhs, prf.prf_qs_loc K);
        (rhs, prf_memo_cnt_loc)]
    (fun tab qs' cnt' => [/\ qs' = qs, cnt' = cnt & prf_memo_log K tab qs cnt]).

Lemma prf_memo_rel_insert tab qs cnt m y s0 s1 :
  (prf_memo_tab_loc K).1 \in domm L ->
  (prf.prf_qs_loc K).1 \in domm L -> prf_memo_cnt_loc.1 \in domm L ->
  heap_ignore L (s0,s1) -> prf_memo_log K tab qs cnt ->
  prf_memo_rel (rcons qs m) cnt.+1
    (s0, set_heap
      (set_heap (set_heap s1 prf_memo_cnt_loc cnt.+1)
        (prf.prf_qs_loc K) (rcons qs m))
      (prf_memo_tab_loc K) (setm tab m y)).
Proof.
move=> ht hq hc hi hl.
split.
- (* Preserve the untouched heap. *)
  apply: heap_ignore_set_r ht _.
  apply: heap_ignore_set_r hq _.
  exact: heap_ignore_set_r hc hi.
- (* Update the memo table and query log. *)
  rewrite !rel_app_cons /= rel_app_nil.
  rewrite -> (get_set_heap_neq _ (prf_memo_tab_loc K) _ (prf.prf_qs_loc K)
    ltac:(reflexivity)) at 1.
  rewrite -> (get_set_heap_eq _ (prf.prf_qs_loc K) _) at 1.
  rewrite -> (get_set_heap_neq _ (prf_memo_tab_loc K) _ prf_memo_cnt_loc
    ltac:(reflexivity)) at 1.
  rewrite -> (get_set_heap_neq _ (prf.prf_qs_loc K) _ prf_memo_cnt_loc
    ltac:(reflexivity)) at 1.
  rewrite -> (get_set_heap_eq _ prf_memo_cnt_loc _) at 1.
  rewrite -> (get_set_heap_eq _ (prf_memo_tab_loc K) _) at 1.
  split; try reflexivity.
  exact: prf_memo_log_set hl.
Qed.

Lemma r_prf_memo_ideal_fresh q qs cnt m :
  (prf_memo_tab_loc K).1 \in domm L ->
  (prf.prf_qs_loc K).1 \in domm L -> prf_memo_cnt_loc.1 \in domm L ->
  m \notin qs -> cnt < q ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel qs cnt (s0,s1) ⦄
    kh_dN K
    ≈ code_link (resolve (R_prf_memo K q) (MQUERY,(kh_M K,kh_N K)) m)
        (prf.PRF_game K q false)
    ⦃ fun '(y0,s0) '(y1,s1) =>
      y0 = y1 /\ prf_memo_rel (rcons qs m) cnt.+1 (s0,s1) ⦄.
Proof.
move=> htl hql hcl hf hb.
apply rpre_hypothesis_rule => s0 s1 [hi hr].
rewrite /rel_app /get_side /= in hr.
case: hr => hq hc hl.
set tab := get_heap s1 (prf_memo_tab_loc K).
have hm : getm tab m = None.
{
  case he: (getm tab m) => [y|]; last reflexivity.
  have hd := proj2 hl m.
  change ((m \in qs) = isSome (getm tab m)) in hd.
  by rewrite he (negbTE hf) in hd.
}
eapply r_pr_code_rhs with (c1' := #put prf_memo_cnt_loc := cnt.+1 ;; #put
  (prf.prf_qs_loc K) := rcons qs m ;; y ← prf_memo_response K false m ;; #put
  (prf_memo_tab_loc K) := setm tab m y ;; ret y).
{
  move=> t0 t1 [h0 h1].
  change (t1 = s1) in h1.
  subst t1.
  exact: (prf_memo_link_miss K q false m s1 tab qs cnt hc erefl hq hl hb hm).
}
rewrite /prf_memo_response.
ssprove_code_simpl.
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0 = s0 /\ t1 = s1); last by [].
eapply (@r_put_rhs (kh_N K) (kh_N K) prf_memo_cnt_loc cnt.+1 _ _ (fun '(t0,t1) =>
  t0=s0 /\ t1=s1)).
apply r_put_rhs.
rewrite <- (@bind_ret (kh_N K) (kh_dN K)) at 1.
eapply r_scheme_bind; first exact: prog_valid.
move=> y; cbv beta.
apply r_put_rhs.
apply r_ret.
move=> t0 t1 h.
do 3 (let t := fresh "t" in case: h => t [h ->]).
case: h => h0 h1.
subst t0 t3.
split; first reflexivity.
exact: prf_memo_rel_insert htl hql hcl hi hl.
Qed.

Fixpoint prf_memo_queries (ms : seq (kh_M K)) : raw_code ('list (kh_N K)) :=
  match ms with
  | [::] => ret [::]
  | m :: rest =>
      y ← (call [ MQUERY ] : { kh_M K ~> kh_N K } m) ;;
      ys ← prf_memo_queries rest ;;
      ret (y :: ys)
  end.

Lemma r_prf_memo_ideal_queries q qs cnt ms :
  (prf_memo_tab_loc K).1 \in domm L ->
  (prf.prf_qs_loc K).1 \in domm L -> prf_memo_cnt_loc.1 \in domm L ->
  uniq (qs ++ ms) -> cnt + size ms <= q ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel qs cnt (s0,s1) ⦄
    sample_seq (kh_dN K) (size ms)
    ≈ code_link (code_link (prf_memo_queries ms) (R_prf_memo K q))
        (prf.PRF_game K q false)
    ⦃ fun '(ys0,s0) '(ys1,s1) =>
      ys0 = ys1 /\ prf_memo_rel (qs ++ ms) (cnt + size ms) (s0,s1) ⦄.
Proof.
move=> htl hql hcl.
elim: ms qs cnt => [|m ms ih] qs cnt hu hb.
- (* Empty query list. *)
  rewrite /= cats0 addn0.
  simplify_linking.
  apply r_ret.
  by move=> s0 s1 hr; split.
- (* Fresh head query followed by the tail. *)
  rewrite /= in hb.
  rewrite /prf_memo_queries -/prf_memo_queries.
  rewrite /sample_seq -/sample_seq.
  cbn [size sample_seq].
  (rewrite !code_link_bind).
  rewrite !bind_ret.
  eapply r_bind with (mid := fun '(y0,s0) '(y1,s1) => y0 = y1 /\ prf_memo_rel (rcons
    qs m) cnt.+1 (s0,s1)).
  + (* Couple the head query. *)
    apply: r_prf_memo_ideal_fresh htl hql hcl _ _.
    * (* The head is fresh. *)
      move: hu.
      rewrite cat_uniq /=.
      by move/and3P=> [_ /norP [hf _] _].
    * (* The head fits the remaining budget. *)
      apply: leq_trans _ hb.
      by rewrite addnS ltnS leq_addr.
  + (* Couple the remaining queries. *)
    move=> y0 y1.
    eapply (@r_fact ('list (kh_N K)) ('list (kh_N K)) (y0 = y1) (fun '(s0,s1) => y0 =
      y1 /\ prf_memo_rel (rcons qs m) cnt.+1 (s0,s1))); first by move=> s0 s1 [he hr].
    move=> ->.
    eapply rpre_weaken_rule with (pre := fun '(s0,s1) => prf_memo_rel (rcons qs m)
      cnt.+1 (s0,s1)); last by move=> s0 s1 [_ hr].
    rewrite !code_link_bind.
    have hu' : uniq (rcons qs m ++ ms) by rewrite cat_rcons.
    have hb' : cnt.+1 + size ms <= q by rewrite addSn -addnS.
    eapply r_bind with (mid := fun '(ys0,s0) '(ys1,s1) => ys0 = ys1 /\ prf_memo_rel
      (rcons qs m ++ ms) (cnt.+1 + size ms) (s0,s1)).
    * (* Apply the induction hypothesis to the tail. *)
      exact: (ih (rcons qs m) cnt.+1 hu' hb').
    * (* Reassemble the output and query history. *)
      move=> ys0 ys1.
      apply r_ret.
      move=> s0 s1 [he hr]; split; first by rewrite he.
      by rewrite cat_rcons addSn -addnS in hr.
Qed.

Lemma prf_memo_queries_valid ls ms :
  ValidCode ls (I_PRF_memo K) (prf_memo_queries ms).
Proof.
elim: ms => [|m ms ih]; first exact: valid_ret.
cbn [prf_memo_queries].
eapply valid_opr; first by fmap_solve.
move=> y.
eapply valid_bind; first exact: ih.
move=> ys.
exact: valid_ret.
Qed.
#[export] Existing Instance prf_memo_queries_valid.
End Memo.

(** Sampling the hidden key before any query is observationally invisible.
    Losslessness is needed when the caller never reaches a PRF query. *)
Lemma prf_presample_key (K : khf) q (LA : Locations)
    (hkey : forall l : Location, fhas LA l -> l.1 != (prf.prf_k_loc K).1)
    (hll : LosslessCode (kh_dK K))
    {T : choiceType} {c : raw_code T} (vc : ValidCode LA (prf.I_PRF K) c) :
  forall h, get_heap h (prf.prf_k_loc K) = None -> forall z,
  dfst (Pr_code (code_link c (prf.PRF_game K q true)) h) z =
  (\dlet_(k <- Pr_fst (kh_dK K))
    dfst (Pr_code (code_link c (prf.PRF_game K q true))
      (set_heap h (prf.prf_k_loc K) (Some k)))) z.
Proof.
induction vc as [a | o x k ho hk ih | l k hl hk ih | l v k hl hk ih | op k hk ih].
- (* An unused hidden key integrates to unit mass. *)
  move=> h he z.
  cbn [code_link].
  rewrite dPr_ret.
  symmetry.
  transitivity ((\dlet_(_ <- Pr_fst (kh_dK K)) dunit a) z).
  { apply: eq_dlet_at => key. by rewrite dPr_ret. }
  by rewrite (Pr_fstC hll).
- (* Both guards precede key initialization. *)
  move=> h he z.
  fmap_invert ho.
  cbn [code_link].
  rewrite resolve_fq.
  cbn [bind].
  rewrite Pr_code_get.
  case hb: (size (get_heap h (prf.prf_qs_loc K)) < q); last first.
  { rewrite assertD_false dPr_bind_fail.
    symmetry; apply: dlet_at0 => key.
    rewrite Pr_code_get get_set_heap_neq // hb assertD_false.
    exact: dPr_bind_fail. }
  rewrite assertD_true.
  cbn [bind].
  case hf: (x \notin get_heap h (prf.prf_qs_loc K)); last first.
  { rewrite assertD_false dPr_bind_fail.
    symmetry; apply: dlet_at0 => key.
    rewrite Pr_code_get get_set_heap_neq // hb assertD_true.
    cbn [bind].
    rewrite hf assertD_false.
    exact: dPr_bind_fail. }
  rewrite assertD_true.
  cbn [bind].
  rewrite Pr_code_put Pr_code_get get_set_heap_neq // he !bind_assoc.
  cbn [bind].
  rewrite dPr_dist.
  apply: eq_dlet_at => key.
  rewrite Pr_code_put.
  rewrite Pr_code_get get_set_heap_neq // hb assertD_true.
  cbn [bind].
  rewrite hf assertD_true.
  cbn [bind].
  rewrite Pr_code_put Pr_code_get get_set_heap_neq // get_set_heap_eq.
  cbn [bind].
  by rewrite set_heap_commut.
- (* Private caller reads cannot observe the key slot. *)
  move=> h he z.
  cbn [code_link].
  have hn := hkey l hl.
  rewrite Pr_code_get (ih _ h he z).
  apply: eq_dlet_at => key.
  by rewrite Pr_code_get get_set_heap_neq.
- (* Private caller writes commute with key initialization. *)
  move=> h he z.
  cbn [code_link].
  have hn := hkey l hl.
  have he' : get_heap (set_heap h l v) (prf.prf_k_loc K) = None.
  { by rewrite get_set_heap_neq // eq_sym. }
  rewrite Pr_code_put (ih (set_heap h l v) he' z).
  apply: eq_dlet_at => key.
  by rewrite Pr_code_put set_heap_commut.
- (* Independent sampling commutes with the hidden key. *)
  move=> h he z.
  cbn [code_link].
  rewrite dPr_sample.
  transitivity ((\dlet_(a <- op.π2) \dlet_(key <- Pr_fst (kh_dK K))
    dfst (Pr_code (code_link (k a) (prf.PRF_game K q true))
      (set_heap h (prf.prf_k_loc K) (Some key)))) z).
  { apply: eq_dlet_at => a. exact: ih a h he z. }
  rewrite dlet_commut.
  apply: eq_dlet_at => key.
  by rewrite dPr_sample.
Qed.

Section Lookup.
Context (K : khf) (L : Locations).

Definition prf_memo_lookup (tab : chMap (kh_M K) (kh_N K)) (m : kh_M K) :
    raw_code (kh_N K × chMap (kh_M K) (kh_N K)) :=
  match getm tab m with
  | Some y => ret (y, tab)
  | None => y ← kh_dN K ;; ret (y, setm tab m y)
  end.

Lemma prf_memo_rel_hit qs cnt s0 s1 :
  prf_memo_cnt_loc.1 \in domm L -> prf_memo_rel K L qs cnt (s0,s1) ->
  prf_memo_rel K L qs cnt.+1 (s0, set_heap s1 prf_memo_cnt_loc cnt.+1).
Proof.
move=> hc [hi hr].
split; first exact: heap_ignore_set_r hc hi.
rewrite /rel_app /get_side /= in hr *.
rewrite -> (get_set_heap_neq _ prf_memo_cnt_loc _ (prf.prf_qs_loc K) ltac:(reflexivity)).
rewrite -> (get_set_heap_neq _ prf_memo_cnt_loc _ (prf_memo_tab_loc K) ltac:(reflexivity)).
rewrite get_set_heap_eq.
case: hr => hqs hcnt hl.
split; try reflexivity; first exact: hqs.
exact: prf_memo_log_hit hl.
Qed.

Lemma r_prf_memo_ideal_lookup q qs cnt tab m :
  (prf_memo_tab_loc K).1 \in domm L ->
  (prf.prf_qs_loc K).1 \in domm L -> prf_memo_cnt_loc.1 \in domm L ->
  cnt < q ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel K L qs cnt (s0,s1) /\
      get_heap s1 (prf_memo_tab_loc K) = tab ⦄
    prf_memo_lookup tab m
    ≈ code_link (resolve (R_prf_memo K q) (MQUERY, (kh_M K, kh_N K)) m)
        (prf.PRF_game K q false)
    ⦃ fun '(yt,s0) '(y,s1) => yt.1 = y /\
      get_heap s1 (prf_memo_tab_loc K) = yt.2 /\
      exists qs', prf_memo_rel K L qs' cnt.+1 (s0,s1) ⦄.
Proof.
move=> ht hq hc hb.
apply rpre_hypothesis_rule => s0 s1 [hr htab].
have hcnt : get_heap s1 prf_memo_cnt_loc = cnt.
{ case: hr => _ hh. by case: hh. }
rewrite /prf_memo_lookup.
case hm: (getm tab m) => [y|].
- (* A cached response leaves the backend history unchanged. *)
  eapply r_pr_code_rhs with (c1' := #put prf_memo_cnt_loc := cnt.+1 ;; ret y).
  { move=> t0 t1 [_ h1].
    change (t1 = s1) in h1; subst t1.
    rewrite Pr_code_put Pr_code_ret.
    apply: prf_memo_link_hit hcnt hb _.
    by rewrite htab. }
  eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0 = s0 /\ t1 = s1); last by [].
  eapply (@r_put_rhs (kh_N K × chMap (kh_M K) (kh_N K)) (kh_N K)
    prf_memo_cnt_loc cnt.+1 _ _ (fun '(t0,t1) => t0 = s0 /\ t1 = s1)).
  apply r_ret.
  move=> t0 t1 [u [[-> ->] ->]].
  split; first reflexivity.
  split; first by rewrite get_set_heap_neq.
  exists qs.
  exact: prf_memo_rel_hit hc hr.
- (* Only a fresh input draws a new output. *)
  have hi : heap_ignore L (s0,s1) := proj1 hr.
  have hlog : prf_memo_log K tab qs cnt.
  { case: hr => _ hh. rewrite /rel_app /get_side /= htab in hh.
    by case: hh. }
  have hqs : get_heap s1 (prf.prf_qs_loc K) = qs.
  { case: hr => _ hh. by case: hh. }
  eapply r_pr_code_rhs with (c1' :=
    #put prf_memo_cnt_loc := cnt.+1 ;;
    #put (prf.prf_qs_loc K) := rcons qs m ;;
    y ← kh_dN K ;;
    #put (prf_memo_tab_loc K) := setm tab m y ;; ret y).
  { move=> t0 t1 [_ h1].
    change (t1 = s1) in h1; subst t1.
    rewrite (prf_memo_link_miss K q false m s1 tab qs cnt hcnt htab hqs hlog hb hm).
    by rewrite /prf_memo_response !bind_assoc. }
  eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0 = s0 /\ t1 = s1); last by [].
  eapply (@r_put_rhs (kh_N K × chMap (kh_M K) (kh_N K)) (kh_N K)
    prf_memo_cnt_loc cnt.+1 _ _ (fun '(t0,t1) => t0 = s0 /\ t1 = s1)).
  apply r_put_rhs.
  eapply r_bind with (mid := fun '(y0,t0) '(y1,t1) => y0 = y1 /\
    set_rhs (prf.prf_qs_loc K) (rcons qs m)
      (set_rhs prf_memo_cnt_loc cnt.+1 (fun '(u0,u1) => u0 = s0 /\ u1 = s1)) (t0,t1)).
  + apply: (r_reflexivity_alt _ _ (prog_valid (kh_dN K))).
    * by move=> [a T'] ha.
    * by move=> [a T'] v ha.
  + move=> y0 y1.
    eapply (@r_put_rhs (kh_N K × chMap (kh_M K) (kh_N K)) (kh_N K)
      (prf_memo_tab_loc K) (setm tab m y1) _ _
      (fun '(u0,u1) => y0 = y1 /\ set_rhs (prf.prf_qs_loc K) (rcons qs m)
        (set_rhs prf_memo_cnt_loc cnt.+1 (fun '(v0,v1) => v0=s0 /\ v1=s1)) (u0,u1))).
    apply r_ret.
    move=> t0 t1 [t [hh ->]].
    case: hh => -> hh.
    do 2 (let u := fresh "u" in case: hh => u [hh ->]).
    case: hh => h0 h1; subst t0 u0.
    split; first reflexivity.
    split; first exact: get_set_heap_eq.
    exists (rcons qs m).
    exact: prf_memo_rel_insert ht hq hc hi hlog.
Qed.
End Lookup.

Lemma r_prf_memo_real_lookup (K : khf) (L : Locations) q qs cnt k m :
  (prf_memo_tab_loc K).1 \in domm L ->
  (prf.prf_qs_loc K).1 \in domm L -> prf_memo_cnt_loc.1 \in domm L ->
  cnt < q ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel K L qs cnt (s0,s1) /\
      get_heap s1 (prf.prf_k_loc K) = Some k /\
      prf_memo_eval K (get_heap s1 (prf_memo_tab_loc K)) k ⦄
    ret (kh_eval K k m)
    ≈ code_link (resolve (R_prf_memo K q) (MQUERY, (kh_M K, kh_N K)) m)
        (prf.PRF_game K q true)
    ⦃ fun '(y0,s0) '(y1,s1) => y0 = y1 /\
      get_heap s1 (prf.prf_k_loc K) = Some k /\
      prf_memo_eval K (get_heap s1 (prf_memo_tab_loc K)) k /\
      exists qs', prf_memo_rel K L qs' cnt.+1 (s0,s1) ⦄.
Proof.
move=> ht hq hc hb.
apply rpre_hypothesis_rule => s0 s1 [hr [hk he]].
have hcnt : get_heap s1 prf_memo_cnt_loc = cnt.
{ case: hr => _ hh. by case: hh. }
set tab := get_heap s1 (prf_memo_tab_loc K).
case hm: (getm tab m) => [y|].
- (* A cached real answer is the same keyed evaluation. *)
  eapply r_pr_code_rhs with (c1' := #put prf_memo_cnt_loc := cnt.+1 ;; ret (kh_eval K k m)).
  { move=> t0 t1 [_ h1].
    change (t1 = s1) in h1; subst t1.
    rewrite Pr_code_put Pr_code_ret.
    exact: prf_memo_link_real_hit hcnt hb he hm. }
  eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0 = s0 /\ t1 = s1); last by [].
  eapply (@r_put_rhs (kh_N K) (kh_N K) prf_memo_cnt_loc cnt.+1 _ _
    (fun '(t0,t1) => t0=s0 /\ t1=s1)).
  apply r_ret.
  move=> t0 t1 [u [[-> ->] ->]].
  split; first reflexivity.
  rewrite !get_set_heap_neq //.
  split; first exact: hk.
  split; first exact: he.
  exists qs.
  exact: prf_memo_rel_hit hc hr.
- (* A fresh answer extends the exact keyed cache. *)
  have hi : heap_ignore L (s0,s1) := proj1 hr.
  have hlog : prf_memo_log K tab qs cnt.
  { case: hr => _ hh. by case: hh. }
  have hqs : get_heap s1 (prf.prf_qs_loc K) = qs.
  { case: hr => _ hh. by case: hh. }
  eapply r_pr_code_rhs with (c1' :=
    #put prf_memo_cnt_loc := cnt.+1 ;;
    #put (prf.prf_qs_loc K) := rcons qs m ;;
    #put (prf_memo_tab_loc K) := setm tab m (kh_eval K k m) ;;
    ret (kh_eval K k m)).
  { move=> t0 t1 [_ h1].
    change (t1=s1) in h1; subst t1.
    rewrite !Pr_code_put Pr_code_ret.
    exact: prf_memo_link_real_miss hcnt erefl hqs hk hlog hb hm. }
  eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1); last by [].
  eapply (@r_put_rhs (kh_N K) (kh_N K) prf_memo_cnt_loc cnt.+1 _ _
    (fun '(t0,t1) => t0=s0 /\ t1=s1)).
  do 2 apply r_put_rhs.
  apply r_ret.
  move=> t0 t1 hh.
  do 3 (let t := fresh "t" in case: hh => t [hh ->]).
  case: hh => h0 h1; subst t0 t3.
  split; first reflexivity.
  rewrite -> (get_set_heap_neq _ (prf_memo_tab_loc K) _ (prf.prf_k_loc K) ltac:(reflexivity)).
  rewrite -> (get_set_heap_neq _ (prf.prf_qs_loc K) _ (prf.prf_k_loc K) ltac:(reflexivity)).
  rewrite -> (get_set_heap_neq _ prf_memo_cnt_loc _ (prf.prf_k_loc K) ltac:(reflexivity)).
  split; first exact: hk.
  split.
  + rewrite get_set_heap_eq.
    exact: prf_memo_eval_set he.
  + exists (rcons qs m).
    exact: prf_memo_rel_insert ht hq hc hi hlog.
Qed.
