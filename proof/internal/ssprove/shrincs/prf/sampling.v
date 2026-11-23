(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.sampling

    A shared secret table queries each scheduled input once. The real table
    agrees with the keyed family on every scheduled input; the ideal table
    contains independent samples. Public seeds are carried by the inputs. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo
  games.prf_memo_coupling games.prf_memo_real_coupling toolkit.sample_seq
  toolkit.sample_seq_facts toolkit.byte_sampling.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.fxmss Require Import shape.
From Shrincs.internal.ssprove.shrincs Require Import prf.schedule.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Fixpoint shrincs_prf_table (ms : seq (kh_M shrincs_khf_prf))
    (ys : seq (kh_N shrincs_khf_prf)) : chMap (kh_M shrincs_khf_prf) (kh_N shrincs_khf_prf) :=
  match ms, ys with
  | m :: ms, y :: ys => setm (shrincs_prf_table ms ys) m y
  | _, _ => emptym
  end.

Lemma shrincs_prf_table_real_lookup ms k m :
  m \in ms ->
  getm (shrincs_prf_table ms [seq kh_eval shrincs_khf_prf k x | x <- ms]) m =
    Some (kh_eval shrincs_khf_prf k m).
Proof.
elim: ms => [|x xs ih]; first by rewrite in_nil.
rewrite in_cons /shrincs_prf_table -/shrincs_prf_table setmE.
case: eqP => [->|hne]; first reflexivity.
exact: ih.
Qed.

Lemma shrincs_prf_table_dom ms ys m :
  size ms = size ys -> (m \in domm (shrincs_prf_table ms ys)) = (m \in ms).
Proof.
elim: ms ys => [|x xs ih] [|y ys].
- by rewrite /shrincs_prf_table domm0 !inE.
- by [].
- by [].
- move=> /= /eqP; rewrite eqSS => /eqP hs.
  rewrite /shrincs_prf_table -/shrincs_prf_table domm_set.
  rewrite !inE.
  by rewrite in_fset1U (ih ys hs).
Qed.

Lemma shrincs_prf_table_cat ms ns xs ys :
  size ms = size xs ->
  shrincs_prf_table (ms ++ ns) (xs ++ ys) =
    unionm (shrincs_prf_table ms xs) (shrincs_prf_table ns ys).
Proof.
elim: ms xs => [|m ms ih] [|x xs] //=.
move/eqP; rewrite eqSS => /eqP hs.
by rewrite (ih xs hs) setm_union.
Qed.

Definition shrincs_prf_derive_table ms :
    raw_code (chMap (kh_M shrincs_khf_prf) (kh_N shrincs_khf_prf)) :=
  ys ← prf_memo_queries shrincs_khf_prf ms ;;
  ret (shrincs_prf_table ms ys).

Definition shrincs_prf_sample_table ms :
    raw_code (chMap (kh_M shrincs_khf_prf) (kh_N shrincs_khf_prf)) :=
  ys ← sample_seq (kh_dN shrincs_khf_prf) (size ms) ;;
  ret (shrincs_prf_table ms ys).

Lemma shrincs_prf_sample_table_cat ms ns :
  shrincs_prf_sample_table (ms ++ ns) =
  (t0 ← shrincs_prf_sample_table ms ;;
   t1 ← shrincs_prf_sample_table ns ;;
   ret (unionm t0 t1)).
Proof.
rewrite /shrincs_prf_sample_table size_cat sample_seq_cat !bind_assoc.
apply: sample_seq_congr => xs hs.
rewrite !bind_assoc.
cbn [bind].
rewrite !bind_assoc.
apply: sample_seq_congr => ys hy.
cbn [bind].
by rewrite (@shrincs_prf_table_cat ms ns xs ys (esym hs)).
Qed.

Lemma shrincs_prf_derive_table_valid ls ms :
  ValidCode ls (I_PRF_memo shrincs_khf_prf) (shrincs_prf_derive_table ms).
Proof.
rewrite /shrincs_prf_derive_table.
eapply valid_bind.
- exact: prf_memo_queries_valid.
- by move=> ys; apply: valid_ret.
Qed.

Lemma r_shrincs_prf_ideal_table (L : Locations) q ms :
  (prf_memo_tab_loc shrincs_khf_prf).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L ->
  uniq ms -> size ms <= q ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel shrincs_khf_prf L [::] 0 (s0,s1) ⦄
    shrincs_prf_sample_table ms
    ≈ code_link (code_link (shrincs_prf_derive_table ms)
        (R_prf_memo shrincs_khf_prf q)) (prf.PRF_game shrincs_khf_prf q false)
    ⦃ fun '(t0,s0) '(t1,s1) => t0 = t1 /\
      prf_memo_rel shrincs_khf_prf L ms (size ms) (s0,s1) ⦄.
Proof.
move=> ht hq hc hu hb.
rewrite /shrincs_prf_sample_table /shrincs_prf_derive_table !code_link_bind.
eapply r_bind with (mid := fun '(ys0,s0) '(ys1,s1) => ys0 = ys1 /\
  prf_memo_rel shrincs_khf_prf L ms (size ms) (s0,s1)).
- have h := @r_prf_memo_ideal_queries shrincs_khf_prf L q [::] 0 ms ht hq hc.
  rewrite cat0s add0n in h.
  exact: h hu hb.
- move=> ys0 ys1.
  simplify_linking.
  apply r_ret.
  by move=> s0 s1 [-> hr]; split.
Qed.

Lemma r_shrincs_prf_real_table (L : Locations) q ms k :
  (prf_memo_tab_loc shrincs_khf_prf).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L ->
  uniq ms -> size ms <= q ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_key_rel shrincs_khf_prf L [::] 0 k (s0,s1) ⦄
    ret (shrincs_prf_table ms [seq kh_eval shrincs_khf_prf k m | m <- ms])
    ≈ code_link (code_link (shrincs_prf_derive_table ms)
        (R_prf_memo shrincs_khf_prf q)) (prf.PRF_game shrincs_khf_prf q true)
    ⦃ fun '(t0,s0) '(t1,s1) => t0 = t1 /\
      prf_memo_key_rel shrincs_khf_prf L ms (size ms) k (s0,s1) ⦄.
Proof.
move=> ht hq hc hu hb.
rewrite /shrincs_prf_derive_table !code_link_bind.
change (ret (shrincs_prf_table ms [seq kh_eval shrincs_khf_prf k m | m <- ms])) with
  (ys ← ret [seq kh_eval shrincs_khf_prf k m | m <- ms] ;;
    ret (shrincs_prf_table ms ys)).
eapply r_bind with (mid := fun '(ys0,s0) '(ys1,s1) => ys0 = ys1 /\
  prf_memo_key_rel shrincs_khf_prf L ms (size ms) k (s0,s1)).
- have h := @r_prf_memo_real_queries shrincs_khf_prf L q [::] 0 ms k ht hq hc.
  rewrite cat0s add0n in h.
  exact: h hu hb.
- move=> ys0 ys1.
  simplify_linking.
  apply r_ret.
  by move=> s0 s1 [-> hr]; split.
Qed.

Corollary r_shrincs_prf_ideal_schedule (L : Locations) pp b d :
  (prf_memo_tab_loc shrincs_khf_prf).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L -> shrincs_fxmss_structure_legal b d ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel shrincs_khf_prf L [::] 0 (s0,s1) ⦄
    shrincs_prf_sample_table (shrincs_prf_schedule pp b d)
    ≈ code_link (code_link (shrincs_prf_derive_table (shrincs_prf_schedule pp b d))
        (R_prf_memo shrincs_khf_prf shrincs_prf_budget))
        (prf.PRF_game shrincs_khf_prf shrincs_prf_budget false)
    ⦃ fun '(t0,s0) '(t1,s1) => t0 = t1 /\
      prf_memo_rel shrincs_khf_prf L (shrincs_prf_schedule pp b d)
        (size (shrincs_prf_schedule pp b d)) (s0,s1) ⦄.
Proof.
exact (fun ht hq hc hl => @r_shrincs_prf_ideal_table L shrincs_prf_budget
  (shrincs_prf_schedule pp b d) ht hq hc (shrincs_prf_schedule_uniq pp b d)
  (shrincs_prf_schedule_budget pp b d hl)).
Qed.

Corollary r_shrincs_prf_real_schedule (L : Locations) pp b d k :
  (prf_memo_tab_loc shrincs_khf_prf).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L -> shrincs_fxmss_structure_legal b d ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_key_rel shrincs_khf_prf L [::] 0 k (s0,s1) ⦄
    ret (shrincs_prf_table (shrincs_prf_schedule pp b d)
      [seq kh_eval shrincs_khf_prf k m | m <- shrincs_prf_schedule pp b d])
    ≈ code_link (code_link (shrincs_prf_derive_table (shrincs_prf_schedule pp b d))
        (R_prf_memo shrincs_khf_prf shrincs_prf_budget))
        (prf.PRF_game shrincs_khf_prf shrincs_prf_budget true)
    ⦃ fun '(t0,s0) '(t1,s1) => t0 = t1 /\
      prf_memo_key_rel shrincs_khf_prf L (shrincs_prf_schedule pp b d)
        (size (shrincs_prf_schedule pp b d)) k (s0,s1) ⦄.
Proof.
exact (fun ht hq hc hl => @r_shrincs_prf_real_table L shrincs_prf_budget
  (shrincs_prf_schedule pp b d) k ht hq hc (shrincs_prf_schedule_uniq pp b d)
  (shrincs_prf_schedule_budget pp b d hl)).
Qed.
