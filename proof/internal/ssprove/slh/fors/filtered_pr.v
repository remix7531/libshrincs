(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.filtered_pr

    The success of a canonical forger against the filtered endpoint, for every
    filter at once. All filters see the same distribution of the state, the
    log and the candidate at the terminal check, so the success probability
    of a filter is the probability of its acceptance under that one
    distribution. Consequently the success splits additively along a
    partition of the filter and is monotone in it. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  toolkit.relational_rules.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import params games bridge.model
  bridge.table fors.coverage fors.cover fors.cover_ideal fors.cover_hop
  fors.filtered_itsr.
From Shrincs.internal.ssprove.slh.sampling Require Import filter.
From extructures Require Import fperm.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Definition slh_data : Type :=
  (((shrincs_slh_secret_table * slh_public_key) * seq slh_message) *
   (slh_message * slh_signature))%type.

(** What the terminal check reads, if it does not abort. *)
Definition slh_check_data (h : heap) (candidate : slh_message * slh_signature) :
    option slh_data :=
  match get_heap h slh_state_loc with
  | Some st =>
      if ~~ get_heap h slh_done_loc
      then Some ((st, get_heap h slh_log_loc), candidate)
      else None
  | None => None
  end.

Lemma slh_acc_check_dist (acc : slh_acc_fn) candidate (h : heap) z :
  dfst (Pr_code (slh_acc_check_body acc candidate) h) z =
  match slh_check_data h candidate with
  | Some d => dunit (acc d.1.1 d.1.2 d.2) z
  | None => 0
  end.
Proof.
rewrite /slh_acc_check_body /slh_check_data.
rewrite Pr_code_get.
case hs: (get_heap h slh_state_loc) => [st|].
- rewrite assertD_true.
  rewrite Pr_code_get.
  case hd: (get_heap h slh_done_loc).
  + cbn [negb].
    rewrite assertD_false dfst_fail.
    by [].
  + cbn [negb].
    rewrite assertD_true.
    rewrite Pr_code_get Pr_code_put.
    rewrite dPr_ret.
    by [].
- cbn [isSome].
  rewrite assertD_false dfst_fail.
  by [].
Qed.

(** The distribution of what the terminal check reads after [X]. *)
Definition slh_data_dist (X : raw_code (slh_message × slh_signature))
    (h : heap) : {distr slh_data / Axioms.R} :=
  \dlet_(p <- Pr_code X h)
    (match slh_check_data p.2 p.1 with
     | Some d => dunit d
     | None => dnull
     end).

Lemma slh_acc_kernel (acc : slh_acc_fn) X (h : heap) :
  dfst (Pr_code (cand ← X ;; slh_acc_check_body acc cand) h) true =
  \P_[slh_data_dist X h] (fun d => acc d.1.1 d.1.2 d.2).
Proof.
rewrite Pr_code_bind dfst_dlet_commut.
have hk : forall p : slh_message * slh_signature * heap,
    dfst (Pr_code (slh_acc_check_body acc p.1) p.2) =
    \dlet_(d <- (match slh_check_data p.2 p.1 with
                 | Some d => dunit d
                 | None => dnull
                 end)) dunit (T:=Datatypes_bool__canonical__choice_Choice)
      (acc d.1.1 d.1.2 d.2).
{ move=> p.
  apply: distr_ext => z.
  rewrite slh_acc_check_dist.
  by case: (slh_check_data p.2 p.1) => [d|];
    [rewrite dlet_unit | rewrite dlet_null dnullE]. }
under eq_dlet => p do rewrite hk.
have hm : forall M : {distr slh_data / Axioms.R},
    (\dlet_(d <- M) dunit (T:=Datatypes_bool__canonical__choice_Choice)
      (acc d.1.1 d.1.2 d.2)) true = \P_[M] (fun d => acc d.1.1 d.1.2 d.2).
{ move=> M.
  rewrite -dmarginE [LHS]pr_pred1 pr_dmargin.
  apply: eq_pr => r /=.
  rewrite /in_mem /=.
  by case: (acc r.1.1 r.1.2 r.2). }
rewrite -hm /slh_data_dist -dlet_dlet.
reflexivity.
Qed.

(** One distribution serves every acceptance predicate. *)
Lemma slh_acc_pr_ex hedged q_s LA c vc :
  exists M : {distr slh_data / Axioms.R}, forall acc : slh_acc_fn,
    Pr' (slh_canonical_forger LA c vc ∘ slh_acc_game acc hedged q_s)%sep true =
    \P_[M] (fun d => acc d.1.1 d.1.2 d.2).
Proof.
pose A := (slh_canonical_forger LA c vc : nom_package).
pose G0 := (slh_acc_game (fun _ _ _ => false) hedged q_s : nom_package).
pose pi := fresh G0 A.
exists (slh_data_dist (code_link (pi ∙ c)
  (slh_acc_game (fun _ _ _ => false) hedged q_s)) empty_heap).
move=> acc.
have hd : disj (pi ∙ A) (slh_acc_game acc hedged q_s : nom_package).
{ have h0 : disj (pi ∙ A) G0 by rewrite disjC; exact: fresh_disjoint.
  exact: h0. }
rewrite (slh_canonical_pr LA c vc _ pi hd) slh_measure_link.
have hlink : code_link (pi ∙ c) (slh_acc_game acc hedged q_s) =
    code_link (pi ∙ c) (slh_acc_game (fun _ _ _ => false) hedged q_s).
{ refine (@code_link_resolve_eq _ (pi ∙ LA) slh_prefix (pi ∙ c) _ _
    (@mcode_valid LA slh_prefix _ pi c vc) _).
  move=> o ho x.
  fmap_invert ho.
  - by rewrite /slh_acc_game /resolve /= coerce_kleisliE.
  - by rewrite /slh_acc_game /resolve /= coerce_kleisliE. }
rewrite hlink.
have hres : forall x, resolve (slh_acc_game acc hedged q_s)
    (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) x =
  slh_acc_check_body acc x
  by move=> x; rewrite /slh_acc_game /resolve /= coerce_kleisliE.
have hb : (cand ← code_link (pi ∙ c)
    (slh_acc_game (fun _ _ _ => false) hedged q_s) ;;
  resolve (slh_acc_game acc hedged q_s)
    (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) cand) =
  (cand ← code_link (pi ∙ c)
    (slh_acc_game (fun _ _ _ => false) hedged q_s) ;;
   slh_acc_check_body acc cand).
{ congr (bind _ _).
  apply: boolp.funext => x.
  exact: hres. }
rewrite hb.
exact: slh_acc_kernel.
Qed.

Lemma slh_filtered_pr_ex hedged q_s LA c vc :
  exists M : {distr slh_data / Axioms.R}, forall K : slh_filter,
    Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_game hedged q_s K)%sep true =
    \P_[M] (fun d => slh_accept K d.1.1 d.1.2 d.2).
Proof.
have [M hM] := slh_acc_pr_ex hedged q_s LA c vc.
exists M => K.
pose A := (slh_canonical_forger LA c vc : nom_package).
have VA : ValidPackage (loc A) slh_interface A_export A by exact _.
rewrite -(@perfect_Pr slh_interface _ _ A VA
  (slh_acc_filtered_perfect K hedged q_s)).
exact: hM.
Qed.

Definition slh_and (K W : slh_filter) : slh_filter :=
  fun keys pk cm sg => K keys pk cm sg && W keys pk cm sg.

Definition slh_andn (K W : slh_filter) : slh_filter :=
  fun keys pk cm sg => K keys pk cm sg && ~~ W keys pk cm sg.

Lemma slh_accept_and K W st log cand :
  slh_accept (slh_and K W) st log cand =
  slh_accept K st log cand && W st.1 st.2 cand.1 cand.2.
Proof. by rewrite /slh_accept /slh_and !andbA. Qed.

Lemma slh_accept_andn K W st log cand :
  slh_accept (slh_andn K W) st log cand =
  slh_accept K st log cand && ~~ W st.1 st.2 cand.1 cand.2.
Proof. by rewrite /slh_accept /slh_andn !andbA. Qed.

(** The success splits along a partition of the filter. *)
Theorem slh_filtered_split hedged q_s LA c vc (K W : slh_filter) :
  Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_game hedged q_s K)%sep true =
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_game hedged q_s (slh_and K W))%sep true +
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_game hedged q_s (slh_andn K W))%sep true.
Proof.
have [M hM] := slh_filtered_pr_ex hedged q_s LA c vc.
rewrite !hM.
have e : \P_[M] (fun d => slh_accept K d.1.1 d.1.2 d.2) =
    \P_[M] [predU (fun d => slh_accept (slh_and K W) d.1.1 d.1.2 d.2) &
                  (fun d => slh_accept (slh_andn K W) d.1.1 d.1.2 d.2)].
{ apply: eq_pr => d.
  rewrite /in_mem /= slh_accept_and slh_accept_andn.
  by case: (slh_accept K _ _ _); case: (W _ _ _ _). }
rewrite e pr_or.
have e0 : \P_[M] [predI (fun d => slh_accept (slh_and K W) d.1.1 d.1.2 d.2) &
                       (fun d => slh_accept (slh_andn K W) d.1.1 d.1.2 d.2)] = 0.
{ rewrite -(pr_pred0 M).
  apply: eq_pr => d.
  rewrite /in_mem /= slh_accept_and slh_accept_andn.
  by case: (slh_accept K _ _ _); case: (W _ _ _ _). }
by rewrite e0 subr0.
Qed.

(** The success is monotone in the filter. *)
Theorem slh_filtered_mono hedged q_s LA c vc (K K' : slh_filter) :
  (forall keys pk cm sg, K' keys pk cm sg -> K keys pk cm sg) ->
  Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_game hedged q_s K')%sep true <=
  Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_game hedged q_s K)%sep true.
Proof.
move=> hKK.
have [M hM] := slh_filtered_pr_ex hedged q_s LA c vc.
rewrite !hM.
apply: le_in_pr => d _.
rewrite /in_mem /= /slh_accept => /andP [hA hK'].
apply/andP; split => //.
exact: hKK.
Qed.
