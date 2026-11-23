(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.initialization

    The first actual scheduled query initializes the shared PRF key.
    This couples eager key sampling to the backend's lazy initialization. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo
  games.prf_memo_state games.prf_memo_coupling games.prf_memo_real_coupling
  toolkit.relational_rules.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.fxmss Require Import shape.
From Shrincs.internal.ssprove.shrincs Require Import prf.schedule prf.sampling.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma r_shrincs_prf_real_first (L : Locations) q m :
  (prf_memo_tab_loc shrincs_khf_prf).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L ->
  (prf.prf_k_loc shrincs_khf_prf).1 \in domm L -> 0 < q ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel shrincs_khf_prf L [::] 0 (s0,s1) /\
      get_heap s1 (prf.prf_k_loc shrincs_khf_prf) = None ⦄
    (k ← kh_dK shrincs_khf_prf ;; ret (k, kh_eval shrincs_khf_prf k m))
    ≈ code_link (resolve (R_prf_memo shrincs_khf_prf q)
        (MQUERY, (kh_M shrincs_khf_prf, kh_N shrincs_khf_prf)) m)
        (prf.PRF_game shrincs_khf_prf q true)
    ⦃ fun '(ky,s0) '(y,s1) => ky.2 = y /\
      prf_memo_key_rel shrincs_khf_prf L [:: m] 1 ky.1 (s0,s1) ⦄.
Proof.
move=> htl hql hcl hkl hb.
apply rpre_hypothesis_rule => s0 s1 [[hi hr] hk].
rewrite /rel_app /get_side /= in hr.
case: hr => hq hc hl.
set tab := get_heap s1 (prf_memo_tab_loc shrincs_khf_prf).
have hm : getm tab m = None.
{
  case he: (getm tab m) => [y|]; last reflexivity.
  have hd := proj2 hl m.
  change ((m \in [::]) = isSome (getm tab m)) in hd.
  by rewrite he in_nil in hd.
}
eapply r_pr_code_rhs with (c1' :=
  #put prf_memo_cnt_loc := 1 ;;
  #put (prf.prf_qs_loc shrincs_khf_prf) := [:: m] ;;
  k ← kh_dK shrincs_khf_prf ;;
  #put (prf.prf_k_loc shrincs_khf_prf) := Some k ;;
  #put (prf_memo_tab_loc shrincs_khf_prf) := setm tab m (kh_eval shrincs_khf_prf k m) ;;
  ret (kh_eval shrincs_khf_prf k m)).
{
  move=> t0 t1 [h0 h1].
  change (t1 = s1) in h1; subst t1.
  rewrite (prf_memo_link_miss shrincs_khf_prf q true m s1 tab [::] 0
    hc erefl hq hl hb hm).
  rewrite /prf_memo_response !Pr_code_put /= Pr_code_get.
  rewrite -> (get_set_heap_neq _ (prf.prf_qs_loc shrincs_khf_prf) _
    (prf.prf_k_loc shrincs_khf_prf) ltac:(reflexivity)).
  rewrite -> (get_set_heap_neq _ prf_memo_cnt_loc _
    (prf.prf_k_loc shrincs_khf_prf) ltac:(reflexivity)).
  rewrite hk.
  reflexivity.
}
eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0 = s0 /\ t1 = s1); last by [].
eapply (@r_put_rhs (kh_K shrincs_khf_prf × kh_N shrincs_khf_prf)
  (kh_N shrincs_khf_prf) prf_memo_cnt_loc 1 _ _
  (fun '(t0,t1) => t0 = s0 /\ t1 = s1)).
apply r_put_rhs.
eapply r_bind with (mid := fun '(k0,t0) '(k1,t1) => k0 = k1 /\
  set_rhs (prf.prf_qs_loc shrincs_khf_prf) [:: m]
    (set_rhs prf_memo_cnt_loc 1 (fun '(u0,u1) => u0 = s0 /\ u1 = s1)) (t0,t1)).
- apply: (r_reflexivity_alt _ _ (prog_valid (kh_dK shrincs_khf_prf))).
  + by move=> [a T] ha.
  + by move=> [a T] v ha.
- move=> k0 k1.
  eapply (@r_put_rhs (kh_K shrincs_khf_prf × kh_N shrincs_khf_prf)
    (kh_N shrincs_khf_prf) (prf.prf_k_loc shrincs_khf_prf) (Some k1) _ _
    (fun '(u0,u1) => k0 = k1 /\ set_rhs (prf.prf_qs_loc shrincs_khf_prf) [:: m]
      (set_rhs prf_memo_cnt_loc 1 (fun '(v0,v1) => v0 = s0 /\ v1 = s1)) (u0,u1))).
  apply r_put_rhs.
  apply r_ret.
  move=> t0 t1 h.
  do 2 (let t := fresh "t" in case: h => t [h ->]).
  case: h => he h; subst k1.
  do 2 (let t := fresh "t" in case: h => t [h ->]).
  case: h => h0 h1.
  subst t0 t4.
  split; first reflexivity.
  rewrite (set_heap_commut (set_heap s1 prf_memo_cnt_loc 1)
    (prf.prf_qs_loc shrincs_khf_prf) [:: m]
    (prf.prf_k_loc shrincs_khf_prf) (Some k0) ltac:(reflexivity)).
  rewrite (set_heap_commut s1 prf_memo_cnt_loc 1
    (prf.prf_k_loc shrincs_khf_prf) (Some k0) ltac:(reflexivity)).
  apply: prf_memo_key_rel_insert htl hql hcl _ hl _.
  + exact: heap_ignore_set_r hkl hi.
  + exact: get_set_heap_eq.
Qed.

Lemma r_shrincs_prf_real_queries (L : Locations) q m ms :
  (prf_memo_tab_loc shrincs_khf_prf).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L ->
  (prf.prf_k_loc shrincs_khf_prf).1 \in domm L ->
  uniq (m :: ms) -> size (m :: ms) <= q ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel shrincs_khf_prf L [::] 0 (s0,s1) /\
      get_heap s1 (prf.prf_k_loc shrincs_khf_prf) = None ⦄
    (k ← kh_dK shrincs_khf_prf ;;
      ret [seq kh_eval shrincs_khf_prf k x | x <- m :: ms])
    ≈ code_link (code_link (prf_memo_queries shrincs_khf_prf (m :: ms))
        (R_prf_memo shrincs_khf_prf q)) (prf.PRF_game shrincs_khf_prf q true)
    ⦃ fun '(ys0,s0) '(ys1,s1) => ys0 = ys1 /\ exists k,
      prf_memo_key_rel shrincs_khf_prf L (m :: ms) (size (m :: ms)) k (s0,s1) ⦄.
Proof.
move=> ht hq hc hk hu hb.
change (k ← kh_dK shrincs_khf_prf ;;
  ret [seq kh_eval shrincs_khf_prf k x | x <- m :: ms]) with
  (ky ← (k ← kh_dK shrincs_khf_prf ;; ret (k, kh_eval shrincs_khf_prf k m)) ;;
   ys ← ret [seq kh_eval shrincs_khf_prf ky.1 x | x <- ms] ;;
   ret (ky.2 :: ys)).
rewrite /prf_memo_queries -/prf_memo_queries !code_link_bind.
eapply r_bind with (mid := fun '(ky,s0) '(y,s1) => ky.2 = y /\
  prf_memo_key_rel shrincs_khf_prf L [:: m] 1 ky.1 (s0,s1)).
- rewrite bind_ret.
  apply: r_shrincs_prf_real_first ht hq hc hk _.
  exact: leq_trans (ltn0Sn _) hb.
- move=> [k y0] y1.
  eapply (@r_fact ('list (kh_N shrincs_khf_prf)) ('list (kh_N shrincs_khf_prf))
    (y0 = y1) (fun '(s0,s1) => y0 = y1 /\
      prf_memo_key_rel shrincs_khf_prf L [:: m] 1 k (s0,s1)));
    first by move=> s0 s1 [he hr].
  move=> he; subst y1.
  eapply rpre_weaken_rule with (pre := fun '(s0,s1) =>
    prf_memo_key_rel shrincs_khf_prf L [:: m] 1 k (s0,s1));
    last by move=> s0 s1 [_ hr].
  rewrite !code_link_bind.
  eapply r_bind with (mid := fun '(ys0,s0) '(ys1,s1) => ys0 = ys1 /\
    prf_memo_key_rel shrincs_khf_prf L (m :: ms) (size (m :: ms)) k (s0,s1)).
  + have h := @r_prf_memo_real_queries shrincs_khf_prf L q [:: m] 1 ms k ht hq hc.
    rewrite add1n in h.
    exact: h hu hb.
  + move=> ys0 ys1.
    simplify_linking.
    apply r_ret.
    move=> s0 s1 [-> hr]; split; first reflexivity.
    by exists k.
Qed.

Lemma r_shrincs_prf_sampled_key_table (L : Locations) q ms :
  (prf_memo_tab_loc shrincs_khf_prf).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L ->
  (prf.prf_k_loc shrincs_khf_prf).1 \in domm L ->
  ms != [::] -> uniq ms -> size ms <= q ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel shrincs_khf_prf L [::] 0 (s0,s1) /\
      get_heap s1 (prf.prf_k_loc shrincs_khf_prf) = None ⦄
    (k ← kh_dK shrincs_khf_prf ;;
      ret (shrincs_prf_table ms [seq kh_eval shrincs_khf_prf k x | x <- ms]))
    ≈ code_link (code_link (shrincs_prf_derive_table ms)
        (R_prf_memo shrincs_khf_prf q)) (prf.PRF_game shrincs_khf_prf q true)
    ⦃ fun '(t0,s0) '(t1,s1) => t0 = t1 /\ exists k,
      prf_memo_key_rel shrincs_khf_prf L ms (size ms) k (s0,s1) ⦄.
Proof.
move=> ht hq hc hk.
case: ms => [|m ms]; first by rewrite eqxx.
move=> _ hu hb.
change (k ← kh_dK shrincs_khf_prf ;;
  ret (shrincs_prf_table (m :: ms) [seq kh_eval shrincs_khf_prf k x | x <- m :: ms])) with
  (ys ← (k ← kh_dK shrincs_khf_prf ;;
    ret [seq kh_eval shrincs_khf_prf k x | x <- m :: ms]) ;;
   ret (shrincs_prf_table (m :: ms) ys)).
rewrite /shrincs_prf_derive_table
  (code_link_bind (prf_memo_queries shrincs_khf_prf (m :: ms)))
  (code_link_bind (code_link (prf_memo_queries shrincs_khf_prf (m :: ms))
    (R_prf_memo shrincs_khf_prf q))).
eapply r_bind with (mid := fun '(ys0,s0) '(ys1,s1) => ys0 = ys1 /\ exists k,
  prf_memo_key_rel shrincs_khf_prf L (m :: ms) (size (m :: ms)) k (s0,s1)).
- exact: r_shrincs_prf_real_queries ht hq hc hk hu hb.
- move=> ys0 ys1.
  simplify_linking.
  apply r_ret.
  by move=> s0 s1 [-> hr]; split.
Qed.

Corollary r_shrincs_prf_sampled_key_schedule (L : Locations) pp b d :
  (prf_memo_tab_loc shrincs_khf_prf).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L ->
  (prf.prf_k_loc shrincs_khf_prf).1 \in domm L ->
  shrincs_fxmss_structure_legal b d ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel shrincs_khf_prf L [::] 0 (s0,s1) /\
      get_heap s1 (prf.prf_k_loc shrincs_khf_prf) = None ⦄
    (k ← kh_dK shrincs_khf_prf ;;
      ret (shrincs_prf_table (shrincs_prf_schedule pp b d)
        [seq kh_eval shrincs_khf_prf k x | x <- shrincs_prf_schedule pp b d]))
    ≈ code_link (code_link (shrincs_prf_derive_table (shrincs_prf_schedule pp b d))
        (R_prf_memo shrincs_khf_prf shrincs_prf_budget))
        (prf.PRF_game shrincs_khf_prf shrincs_prf_budget true)
    ⦃ fun '(t0,s0) '(t1,s1) => t0 = t1 /\ exists k,
      prf_memo_key_rel shrincs_khf_prf L (shrincs_prf_schedule pp b d)
        (size (shrincs_prf_schedule pp b d)) k (s0,s1) ⦄.
Proof.
exact (fun ht hq hc hk hl => @r_shrincs_prf_sampled_key_table L shrincs_prf_budget
  (shrincs_prf_schedule pp b d) ht hq hc hk (shrincs_prf_schedule_nonempty pp b d)
  (shrincs_prf_schedule_uniq pp b d) (shrincs_prf_schedule_budget pp b d hl)).
Qed.
