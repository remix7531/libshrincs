(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.cover_hop

    The ITSR hop of the stateless forgery classifier. The success of a
    canonical forger against the ideal-key endpoint is the sum of its
    success with an ITSR-covered forgery and with an uncovered one. The
    covered part is an advantage of the ITSR game. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  toolkit.relational_rules.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import params games fors.coverage
  fors.cover fors.cover_ideal.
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

(** Linearity of the terminal bit: three final bit functions, the third the
    disjoint union of the first two, give additive success probabilities. *)
Lemma pr_bind_ret_add {S : choice_type} (c : raw_code S)
    (f1 f2 f3 : S -> bool) (h : heap) :
  (forall x, f3 x = orb (f1 x) (f2 x)) ->
  (forall x, negb (andb (f1 x) (f2 x))) ->
  dfst (Pr_code (x ← c ;; ret (f3 x)) h) true =
  dfst (Pr_code (x ← c ;; ret (f1 x)) h) true +
  dfst (Pr_code (x ← c ;; ret (f2 x)) h) true.
Proof.
move=> h3 hd.
have hkey : forall f : S -> bool,
    dfst (Pr_code (x ← c ;; ret (f x)) h) true =
    \P_[Pr_code c h] (fun p => f p.1).
{ move=> f.
  rewrite Pr_code_bind dfst_dlet_commut.
  under eq_dlet => x do rewrite Pr_code_ret dmarginE dlet_unit_ext.
  have -> : (\dlet_(x <- Pr_code c h)
      dunit (T:=Datatypes_bool__canonical__choice_Choice) (f x.1, x.2).1) =
    dmargin (fun x => f x.1) (Pr_code c h) by rewrite dmarginE.
  rewrite [LHS]pr_pred1 pr_dmargin.
  apply: eq_pr => p /=.
  rewrite /in_mem /=.
  by case: (f p.1). }
rewrite !hkey.
have e3 : \P_[Pr_code c h] (fun p => f3 p.1) =
    \P_[Pr_code c h] [predU (fun p => f1 p.1) & (fun p => f2 p.1)].
{ apply: eq_pr => p.
  rewrite /in_mem /= h3.
  by []. }
rewrite e3 pr_or.
have e0 : \P_[Pr_code c h]
    [predI (fun p => f1 p.1) & (fun p => f2 p.1)] = 0.
{ rewrite -(pr_pred0 (Pr_code c h)).
  apply: eq_pr => p.
  rewrite /in_mem /=.
  by move: (hd p.1); case: (f1 p.1); case: (f2 p.1). }
by rewrite e0 subr0.
Qed.

(** Linking depends only on the imported operations of the code. *)
Lemma code_link_resolve_eq {A : choiceType} L I (c : raw_code A)
    (p p' : raw_package) :
  ValidCode L I c ->
  (forall o, fhas I o -> forall x, resolve p o x = resolve p' o x) ->
  code_link c p = code_link c p'.
Proof.
move=> hc hp.
elim: hc => [x|o x k ho hv ih|l k hl hv ih|l v k hl hv ih|op k hv ih] /=.
- by [].
- rewrite (hp o ho x).
  congr (bind _ _).
  exact: functional_extensionality ih.
- congr (getr _ _).
  exact: functional_extensionality ih.
- by rewrite ih.
- congr (sampler _ _).
  exact: functional_extensionality ih.
Qed.

(** What the terminal check computes, if it does not abort. *)
Definition slh_check_pair (acc : slh_acc_fn) (h : heap) (candidate : slh_message * slh_signature) :
    option (bool * bool) :=
  match get_heap h slh_state_loc with
  | Some st =>
      if (~~ get_heap h slh_done_loc) && (~~ get_heap h itsr.itsr_done_loc)
      then Some (acc st (get_heap h slh_log_loc) candidate,
        itsr.itsr_win shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_g
          (get_heap h slh_itsr_log_loc) (slh_itsr_input st.2 candidate))
      else None
  | None => None
  end.

Lemma dfst_fail (T : choice_type) (h : heap) (z : T) :
  dfst (Pr_code (fail : raw_code T) h) z = 0.
Proof. by rewrite /fail dPr_sample dlet_null_ext dnullE. Qed.

Lemma slh_cover_check_dist acc f candidate (h : heap) z :
  dfst (Pr_code (slh_cover_check_body acc f candidate) h) z =
  match slh_check_pair acc h candidate with
  | Some r => dunit (f r.1 r.2) z
  | None => 0
  end.
Proof.
rewrite /slh_cover_check_body /slh_check_pair.
rewrite Pr_code_get.
case hs: (get_heap h slh_state_loc) => [st|].
- rewrite assertD_true.
  rewrite Pr_code_get.
  case hd: (get_heap h slh_done_loc).
  + cbn [negb andb].
    rewrite assertD_false dfst_fail.
    by [].
  + cbn [negb andb].
    rewrite assertD_true.
    rewrite Pr_code_get Pr_code_put Pr_code_get.
    rewrite get_set_heap_neq //.
    case hid: (get_heap h itsr.itsr_done_loc).
    * cbn [negb andb].
      rewrite assertD_false dfst_fail.
      by [].
    * cbn [negb andb].
      rewrite assertD_true Pr_code_put Pr_code_get.
      rewrite !get_set_heap_neq //.
      rewrite dPr_ret.
      by [].
- cbn [isSome].
  rewrite assertD_false dfst_fail.
  by [].
Qed.

(** The distribution of what the terminal check computes after [X]. *)
Definition slh_pair_dist (acc : slh_acc_fn) (X : raw_code (slh_message × slh_signature))
    (h : heap) : {distr (bool * bool)%type / Axioms.R} :=
  \dlet_(p <- Pr_code X h)
    (match slh_check_pair acc p.2 p.1 with
     | Some r => dunit r
     | None => dnull
     end).

Lemma slh_pr_check_kernel acc X f (h : heap) :
  dfst (Pr_code (cand ← X ;; slh_cover_check_body acc f cand) h) true =
  \P_[slh_pair_dist acc X h] (fun r => f r.1 r.2).
Proof.
rewrite Pr_code_bind dfst_dlet_commut.
have hk : forall p : slh_message * slh_signature * heap,
    dfst (Pr_code (slh_cover_check_body acc f p.1) p.2) =
    \dlet_(r <- (match slh_check_pair acc p.2 p.1 with
                 | Some r => dunit r
                 | None => dnull
                 end)) dunit (T:=Datatypes_bool__canonical__choice_Choice)
      (f r.1 r.2).
{ move=> p.
  apply: distr_ext => z.
  rewrite slh_cover_check_dist.
  by case: (slh_check_pair acc p.2 p.1) => [r|];
    [rewrite dlet_unit | rewrite dlet_null dnullE]. }
under eq_dlet => p do rewrite hk.
have hm : forall M : {distr (bool * bool)%type / Axioms.R},
    (\dlet_(r <- M) dunit (T:=Datatypes_bool__canonical__choice_Choice)
      (f r.1 r.2)) true = \P_[M] (fun r => f r.1 r.2).
{ move=> M.
  rewrite -dmarginE [LHS]pr_pred1 pr_dmargin.
  apply: eq_pr => r /=.
  rewrite /in_mem /=.
  by case: (f r.1 r.2). }
rewrite -hm /slh_pair_dist -dlet_dlet.
reflexivity.
Qed.

(** Three terminal bit functions, the third the disjoint union of the first
    two, give additive success probabilities. *)
Lemma pr_pair_add (M : {distr (bool * bool)%type / Axioms.R})
    (f1 f2 f3 : bool -> bool -> bool) :
  (forall a w, f3 a w = orb (f1 a w) (f2 a w)) ->
  (forall a w, negb (andb (f1 a w) (f2 a w))) ->
  \P_[M] (fun r => f3 r.1 r.2) =
  \P_[M] (fun r => f1 r.1 r.2) + \P_[M] (fun r => f2 r.1 r.2).
Proof.
move=> h3 hd.
have e3 : \P_[M] (fun r => f3 r.1 r.2) =
    \P_[M] [predU (fun r => f1 r.1 r.2) & (fun r => f2 r.1 r.2)].
{ apply: eq_pr => p.
  rewrite /in_mem /= h3.
  by []. }
rewrite e3 pr_or.
have e0 : \P_[M]
    [predI (fun r => f1 r.1 r.2) & (fun r => f2 r.1 r.2)] = 0.
{ rewrite -(pr_pred0 M).
  apply: eq_pr => p.
  rewrite /in_mem /=.
  by move: (hd p.1 p.2); case: (f1 p.1 p.2); case: (f2 p.1 p.2). }
by rewrite e0 subr0.
Qed.

Lemma slh_pr_check_false (M : {distr (bool * bool)%type / Axioms.R}) :
  \P_[M] (fun r => (fun a (w : bool) => false) r.1 r.2) = 0.
Proof.
rewrite -(pr_pred0 M).
by apply: eq_pr => p.
Qed.

Lemma slh_measure_link (c : raw_code (slh_message × slh_signature))
    (G : raw_package) :
  code_link (slh_measure c) G =
  (cand ← code_link c G ;;
   resolve G (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) cand).
Proof.
rewrite /slh_measure code_link_bind.
congr (bind _ _).
apply: boolp.funext => cand.
cbn [code_link].
by rewrite bind_ret.
Qed.

Lemma slh_canonical_pr LA c vc (G : game slh_interface) (pi : {fperm atom}) :
  disj (pi ∙ (slh_canonical_forger LA c vc : nom_package))
    (G : nom_package) ->
  Pr' (slh_canonical_forger LA c vc ∘ G)%sep true =
  dfst (Pr_code (code_link (slh_measure (pi ∙ c)) G) empty_heap) true.
Proof.
move=> hd.
rewrite -{1}(@rename_alpha _ (slh_canonical_forger LA c vc : nom_package) pi).
rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link.
rewrite -rename_resolve slh_forger_run slh_measure_rename.
by [].
Qed.

Lemma slh_cover_pr acc hedged q_s LA c vc f (pi : {fperm atom}) :
  disj (pi ∙ (slh_canonical_forger LA c vc : nom_package))
    (slh_cover_game acc hedged q_s f : nom_package) ->
  Pr' (slh_canonical_forger LA c vc ∘ slh_cover_game acc hedged q_s f)%sep true =
  \P_[slh_pair_dist acc (code_link (pi ∙ c)
    (slh_cover_game acc hedged q_s (fun a _ => a))) empty_heap]
    (fun r => f r.1 r.2).
Proof.
move=> hd.
rewrite (slh_canonical_pr LA c vc _ pi hd) slh_measure_link.
have hres : forall x, resolve (slh_cover_game acc hedged q_s f)
    (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) x =
  slh_cover_check_body acc f x
  by move=> x; rewrite /slh_cover_game /resolve /= coerce_kleisliE.
have hlink : code_link (pi ∙ c) (slh_cover_game acc hedged q_s f) =
    code_link (pi ∙ c) (slh_cover_game acc hedged q_s (fun a _ => a)).
{ refine (@code_link_resolve_eq _ (pi ∙ LA) slh_prefix (pi ∙ c) _ _
    (@mcode_valid LA slh_prefix _ pi c vc) _).
  move=> o ho x.
  fmap_invert ho.
  - by rewrite /slh_cover_game /resolve /= coerce_kleisliE.
  - by rewrite /slh_cover_game /resolve /= coerce_kleisliE. }
rewrite hlink.
have hb : (cand ← code_link (pi ∙ c)
    (slh_cover_game acc hedged q_s (fun a _ => a)) ;;
  resolve (slh_cover_game acc hedged q_s f)
    (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) cand) =
  (cand ← code_link (pi ∙ c) (slh_cover_game acc hedged q_s (fun a _ => a)) ;;
   slh_cover_check_body acc f cand).
{ congr (bind _ _).
  apply: boolp.funext => x.
  exact: hres. }
rewrite hb.
exact: slh_pr_check_kernel.
Qed.

Lemma pr_pair_zero (M : {distr (bool * bool)%type / Axioms.R})
    (f : bool -> bool -> bool) :
  (forall a w, f a w = false) -> \P_[M] (fun r => f r.1 r.2) = 0.
Proof.
move=> hf.
rewrite -(pr_pred0 M).
apply: eq_pr => p.
by rewrite /in_mem /= hf.
Qed.

(** The ITSR hop. The success of a canonical forger against the ideal-key
    endpoint is the ITSR advantage of the forger composed with the reduction,
    plus its success with a forgery that is accepted and not covered by the
    digests of the signed messages. *)
Theorem slh_itsr_hop_acc acc hedged q_s LA c vc :
  Pr' (slh_canonical_forger LA c vc ∘
    slh_acc_game acc hedged q_s)%sep true =
  AdvOf (shrincs_itsr_game q_s)
    (slh_canonical_forger LA c vc ∘ slh_itsr_reduction acc hedged q_s)%sep +
  Pr' (slh_canonical_forger LA c vc ∘
    slh_cover_game acc hedged q_s (fun a w => a && ~~ w))%sep true.
Proof.
pose A := (slh_canonical_forger LA c vc : nom_package).
have VA : ValidPackage (loc A) slh_interface A_export A by exact _.
pose pi := fresh (slh_cover_game acc hedged q_s (fun a _ => a) : nom_package) A.
have hdis : forall f,
    disj (pi ∙ A) (slh_cover_game acc hedged q_s f : nom_package).
{ move=> f.
  have h0 : disj (pi ∙ A)
      (slh_cover_game acc hedged q_s (fun a _ => a) : nom_package)
    by rewrite disjC; exact: fresh_disjoint.
  exact: h0. }
rewrite AdvE.
have hP := fun f => slh_cover_pr acc hedged q_s LA c vc f pi (hdis f).
have hI : forall b : bool,
    Pr' ((slh_canonical_forger LA c vc ∘ slh_itsr_reduction acc hedged q_s) ∘
      shrincs_itsr_game q_s b)%sep true =
    Pr' (slh_canonical_forger LA c vc ∘
      slh_cover_game acc hedged q_s (fun a w => a && (b && w)))%sep true.
{ move=> b.
  rewrite -sep_link_assoc.
  symmetry.
  exact: (@perfect_Pr slh_interface _ _ A VA
    (slh_itsr_reduction_perfect acc hedged q_s b)). }
rewrite (@perfect_Pr slh_interface _ _ A VA
  (slh_cover_ideal_perfect acc hedged q_s)).
pose M := slh_pair_dist acc
  (code_link (pi ∙ c) (slh_cover_game acc hedged q_s (fun a _ => a))) empty_heap.
have e1 : Pr' (A ∘ slh_cover_game acc hedged q_s (fun a _ => a)) true =
    \P_[M] (fun r => r.1) := hP (fun a _ => a).
have e2 : Pr' ((slh_canonical_forger LA c vc ∘
      slh_itsr_reduction acc hedged q_s) ∘ shrincs_itsr_game q_s true) true =
    \P_[M] (fun r => r.1 && r.2) :=
  eq_trans (hI true) (hP (fun a w => a && (true && w))).
have e3 : Pr' ((slh_canonical_forger LA c vc ∘
      slh_itsr_reduction acc hedged q_s) ∘ shrincs_itsr_game q_s false) true = 0 :=
  eq_trans (hI false) (eq_trans (hP (fun a w => a && (false && w)))
    (pr_pair_zero M (fun a w => a && (false && w))
      (fun a w => ltac:(by case: a)))).
have e4 : Pr' (slh_canonical_forger LA c vc ∘
      slh_cover_game acc hedged q_s (fun a w => a && ~~ w)) true =
    \P_[M] (fun r => r.1 && ~~ r.2) := hP (fun a w => a && ~~ w).
rewrite e1 e2 e3 e4 subr0 ger0_norm.
- exact: ge0_pr.
- apply: (pr_pair_add M (fun a w => a && w) (fun a w => a && ~~ w)
    (fun a _ => a)).
  + move=> a w.
    by case: a; case: w.
  + move=> a w.
    by case: a; case: w.
Qed.
