(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.cover_ideal

    The cover game is the ideal-key stateless endpoint with ghost ITSR
    bookkeeping. Its extra aborts never fire: the ITSR game is done exactly
    when the endpoint is, and it has seen no more fresh randomizers than
    signing attempts. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  toolkit.relational_rules.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import params games fors.coverage
  fors.cover.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(** The ITSR bookkeeping never aborts: it is done exactly when the
    endpoint is, and it has seen no more fresh randomizers than signing
    attempts. *)
Definition slh_cover_inv : precond :=
  heap_ignore slh_itsr_locations
  ⋊ couple_rhs itsr.itsr_done_loc slh_done_loc eq
  ⋊ couple_rhs itsr.itsr_count_loc slh_count_loc (fun a b => (a <= b)%nat).

Lemma slh_cover_inv_get (l : Location) :
  l.1 \notin domm slh_itsr_locations -> get_pre_cond l slh_cover_inv.
Proof. move=> hn s0 s1 [[hig _] _]. exact: hig. Qed.

Lemma slh_itsr_locs_key (n : nat) :
  n \in [:: 3100; 3101; 3102; 3103; 3104] ->
  n \notin domm slh_itsr_locations.
Proof.
rewrite /slh_itsr_locations !domm_set domm0 !in_fset1U !in_fset0 /=.
rewrite !inE.
move=> h.
apply/negP => h2.
move: h h2.
rewrite !orbF => h1 h2.
case/orP: h1 => [/eqP e|h1]; first by (subst; move: h2 => /=).
case/orP: h1 => [/eqP e|h1]; first by (subst; move: h2 => /=).
case/orP: h1 => [/eqP e|h1]; first by (subst; move: h2 => /=).
case/orP: h1 => [/eqP e|/eqP e]; by (subst; move: h2 => /=).
Qed.

Lemma r_get_sync_inv {A B : choiceType} (ℓ : Location) (pre : precond)
    (k0 : ℓ -> raw_code A) (k1 : ℓ -> raw_code B) (post : postcond A B) :
  (forall s0 s1, pre (s0, s1) -> get_heap s0 ℓ = get_heap s1 ℓ) ->
  (forall x, ⊢ ⦃ fun '(s0, s1) => pre (s0, s1) /\ get_heap s0 ℓ = x /\
    get_heap s1 ℓ = x ⦄ k0 x ≈ k1 x ⦃ post ⦄) ->
  ⊢ ⦃ pre ⦄ x ← get ℓ ;; k0 x ≈ x ← get ℓ ;; k1 x ⦃ post ⦄.
Proof.
move=> hs h.
eapply (rpre_weaken_rule (fun '(s0, s1) => pre (s0, s1))); last first.
{ by move=> s0 s1 hp. }
eapply r_get_remember_lhs => x.
eapply r_get_remember_rhs => y.
eapply (r_fact (x = y)).
- move=> s0 s1 [[hpre hl] hr].
  rewrite -hl -hr.
  exact: hs.
- move=> e.
  subst y.
  eapply rpre_weaken_rule; first exact: h.
  move=> s0 s1 [[hpre hl] hr].
  by split; last split; [|rewrite -hl|rewrite -hr].
Qed.

Lemma r_get_sync_pre {A B : choiceType} (ℓ : Location) (pre : precond)
    (k0 : ℓ -> raw_code A) (k1 : ℓ -> raw_code B) (post : postcond A B) :
  (forall s0 s1, pre (s0, s1) -> get_heap s0 ℓ = get_heap s1 ℓ) ->
  (forall x, ⊢ ⦃ pre ⦄ k0 x ≈ k1 x ⦃ post ⦄) ->
  ⊢ ⦃ pre ⦄ x ← get ℓ ;; k0 x ≈ x ← get ℓ ;; k1 x ⦃ post ⦄.
Proof.
move=> hs h.
apply: r_get_sync_inv => // x.
eapply rpre_weaken_rule; first exact: h.
by move=> s0 s1 [hp _].
Qed.

Lemma r_put_sync_inv {A B : choiceType} (ℓ : Location) (v : ℓ)
    (pre pre' : precond) (c0 : raw_code A) (c1 : raw_code B)
    (post : postcond A B) :
  (forall s0 s1, pre (s0, s1) ->
    pre' (set_heap s0 ℓ v, set_heap s1 ℓ v)) ->
  ⊢ ⦃ pre' ⦄ c0 ≈ c1 ⦃ post ⦄ ->
  ⊢ ⦃ pre ⦄ #put ℓ := v ;; c0 ≈ #put ℓ := v ;; c1 ⦃ post ⦄.
Proof.
move=> hp h.
eapply (rpre_weaken_rule (fun '(s0, s1) => pre (s0, s1))); last first.
{ by move=> s0 s1 hpre. }
apply: r_put_vs_put.
eapply (rpre_weaken_rule pre'); first exact: h.
by move=> s0 s1 [s1' [[s0' [hpre ->]] ->]]; exact: hp.
Qed.

Lemma slh_cover_inv_elim s0 s1 :
  slh_cover_inv (s0, s1) ->
  heap_ignore slh_itsr_locations (s0, s1) /\
  get_heap s1 itsr.itsr_done_loc = get_heap s1 slh_done_loc /\
  (get_heap s1 itsr.itsr_count_loc <= get_heap s1 slh_count_loc)%nat.
Proof. by move=> [[hig hd] hc]. Qed.

Lemma slh_cover_inv_intro s0 s1 :
  heap_ignore slh_itsr_locations (s0, s1) ->
  get_heap s1 itsr.itsr_done_loc = get_heap s1 slh_done_loc ->
  (get_heap s1 itsr.itsr_count_loc <= get_heap s1 slh_count_loc)%nat ->
  slh_cover_inv (s0, s1).
Proof. by move=> hig hd hc; split; first split. Qed.

(** The state of a signing attempt that has passed its checks: the ITSR game
    has seen at most [m] fresh randomizers and the endpoint counts [n]. *)
Definition slh_sign_pre (m n : nat) : precond := fun '(s0, s1) =>
  heap_ignore slh_itsr_locations (s0, s1) /\
  get_heap s1 itsr.itsr_done_loc = false /\
  (get_heap s1 itsr.itsr_count_loc <= m)%nat /\
  get_heap s1 slh_done_loc = false /\
  get_heap s1 slh_count_loc = n.

Lemma slh_sign_pre_of_inv s0 s1 c :
  slh_cover_inv (s0, s1) -> get_heap s1 slh_done_loc = false ->
  get_heap s1 slh_count_loc = c -> slh_sign_pre c c (s0, s1).
Proof.
move=> hi hd hc.
have [hig [hid hic]] := slh_cover_inv_elim _ _ hi.
split => //.
split; first by rewrite hid.
split; first by rewrite -hc.
by split.
Qed.

Lemma slh_sign_pre_to_inv s0 s1 m n :
  (m <= n)%nat -> slh_sign_pre m n (s0, s1) -> slh_cover_inv (s0, s1).
Proof.
move=> hmn [hig [hid [hic [hd hn]]]].
apply: slh_cover_inv_intro => //.
- by rewrite hid hd.
- by rewrite hn; exact: leq_trans hic hmn.
Qed.

Lemma slh_sign_pre_put_count s0 s1 m c v :
  slh_sign_pre m c (s0, s1) ->
  slh_sign_pre m v (set_heap s0 slh_count_loc v, set_heap s1 slh_count_loc v).
Proof.
move=> [hig [hid [hic [hd hn]]]].
split; first exact: put_pre_cond_heap_ignore.
split; first by rewrite get_set_heap_neq.
split; first by rewrite get_set_heap_neq.
split; first by rewrite get_set_heap_neq.
by rewrite get_set_heap_eq.
Qed.

Lemma slh_sign_pre_put_log s0 s1 m n v :
  slh_sign_pre m n (s0, s1) ->
  slh_sign_pre m n (set_heap s0 slh_log_loc v, set_heap s1 slh_log_loc v).
Proof.
move=> [hig [hid [hic [hd hn]]]].
split; first exact: put_pre_cond_heap_ignore.
by rewrite !get_set_heap_neq.
Qed.

Lemma slh_sign_pre_put_table s0 s1 m n v :
  slh_sign_pre m n (s0, s1) ->
  slh_sign_pre m n
    (set_heap s0 slh_randomizers_loc v, set_heap s1 slh_randomizers_loc v).
Proof.
move=> [hig [hid [hic [hd hn]]]].
split; first exact: put_pre_cond_heap_ignore.
by rewrite !get_set_heap_neq.
Qed.

Lemma slh_sign_pre_put_ilog s0 s1 m n v :
  slh_sign_pre m n (s0, s1) ->
  slh_sign_pre m n (s0, set_heap s1 slh_itsr_log_loc v).
Proof.
move=> [hig [hid [hic [hd hn]]]].
split.
- apply: heap_ignore_set_r => //.
  by rewrite /slh_itsr_locations !domm_set domm0 !in_fset1U !in_fset0.
- by rewrite !get_set_heap_neq.
Qed.

Lemma slh_sign_pre_put_icount s0 s1 m n x :
  slh_sign_pre m n (s0, s1) -> get_heap s1 itsr.itsr_count_loc = x ->
  slh_sign_pre m.+1 n (s0, set_heap s1 itsr.itsr_count_loc x.+1).
Proof.
move=> [hig [hid [hic [hd hn]]]] hx.
split.
- apply: heap_ignore_set_r => //.
  by rewrite /slh_itsr_locations !domm_set domm0 !in_fset1U !in_fset0.
split; first by rewrite get_set_heap_neq.
split; first by rewrite get_set_heap_eq ltnS -hx.
split; first by rewrite get_set_heap_neq.
by rewrite get_set_heap_neq.
Qed.

Lemma slh_sign_pre_get s0 s1 m n (l : Location) :
  l.1 \in [:: 3100; 3101; 3102; 3103; 3104] ->
  slh_sign_pre m n (s0, s1) -> get_heap s0 l = get_heap s1 l.
Proof.
move=> hl [hig _].
apply: hig.
exact: slh_itsr_locs_key.
Qed.

Definition slh_pre_done (d : bool) : precond := fun '(s0, s1) =>
  slh_cover_inv (s0, s1) /\ get_heap s1 slh_done_loc = d.

Lemma slh_pre_done_get (d : bool) s0 s1 (l : Location) :
  l.1 \in [:: 3100; 3101; 3102; 3103; 3104] ->
  slh_pre_done d (s0, s1) -> get_heap s0 l = get_heap s1 l.
Proof.
move=> hl [hi _].
exact: (slh_cover_inv_get l (slh_itsr_locs_key _ hl) s0 s1 hi).
Qed.

Lemma r_assertD_rhs_pre {A : choiceType} {B : choice_type} (b : bool)
    (pre : precond) (c0 : raw_code A) (f : b = true -> raw_code B)
    (post : postcond A B) :
  (forall s0 s1, pre (s0, s1) -> b = true) ->
  (forall e : b = true, ⊢ ⦃ pre ⦄ c0 ≈ f e ⦃ post ⦄) ->
  ⊢ ⦃ pre ⦄ c0 ≈ assertD b f ⦃ post ⦄.
Proof.
move: f; case: b => f hb h; first exact: h.
by apply rpre_hypothesis_rule => s0 s1 /hb.
Qed.

Lemma r_get_rhs_val {A B : choiceType} (ℓ : Location) (pre : precond)
    (c0 : raw_code A) (k1 : ℓ -> raw_code B) (post : postcond A B) :
  (forall x, ⊢ ⦃ fun '(s0, s1) => pre (s0, s1) /\ get_heap s1 ℓ = x ⦄
    c0 ≈ k1 x ⦃ post ⦄) ->
  ⊢ ⦃ pre ⦄ c0 ≈ x ← get ℓ ;; k1 x ⦃ post ⦄.
Proof.
move=> h.
eapply (rpre_weaken_rule (fun '(s0, s1) => pre (s0, s1))); last first.
{ by move=> s0 s1 hp. }
eapply r_get_remember_rhs => x.
eapply rpre_weaken_rule; first exact: h.
by move=> s0 s1 [hp hr].
Qed.

Lemma r_put_rhs_raw {A B : choiceType} (ℓ : Location) (v : ℓ)
    (pre pre' : precond) (c0 : raw_code A) (c1 : raw_code B)
    (post : postcond A B) :
  (forall s0 s1, pre (s0, s1) -> pre' (s0, set_heap s1 ℓ v)) ->
  ⊢ ⦃ pre' ⦄ c0 ≈ c1 ⦃ post ⦄ ->
  ⊢ ⦃ pre ⦄ c0 ≈ #put ℓ := v ;; c1 ⦃ post ⦄.
Proof.
move=> hp h.
eapply (rpre_weaken_rule (fun '(s0, s1) => pre (s0, s1))); last first.
- by move=> s0 s1 hpre.
- apply: (r_put_rhs_weak ℓ v pre pre' c0 c1 post hp).
  eapply (rpre_weaken_rule pre'); first exact: h.
  by move=> s0 s1 hpre.
Qed.

(** A fresh randomizer: the ideal sampler against the ITSR bookkeeping. *)
Lemma slh_fresh_perfect q_s c pk cm :
  (c < q_s)%nat ->
  ⊢ ⦃ slh_sign_pre c c.+1 ⦄
    slh_ideal_fresh pk cm ≈ slh_cover_fresh q_s pk cm
  ⦃ fun '(a, s0) '(b, s1) => a = b /\ slh_sign_pre c.+1 c.+1 (s0, s1) ⦄.
Proof.
move=> hc.
rewrite /slh_ideal_fresh /slh_cover_fresh.
eapply r_get_rhs_val => idn.
eapply r_assertD_rhs_pre.
{ move=> s0 s1 [[_ [hid _]] hx].
  by rewrite -hx hid. }
move=> hidn.
eapply r_get_rhs_val => ic.
eapply r_assertD_rhs_pre.
{ move=> s0 s1 [[[_ [_ [hic _]]] _] hx].
  rewrite -hx.
  exact: leq_ltn_trans hic hc. }
move=> hlt.
eapply (r_put_rhs_raw _ _ _ (slh_sign_pre c.+1 c.+1)).
{ move=> s0 s1 [[hp _] hx].
  exact: slh_sign_pre_put_icount hp hx. }
rewrite -[X in ⊢ ⦃ _ ⦄ X ≈ _ ⦃ _ ⦄]bind_ret.
eapply r_scheme_bind; [exact _|].
move=> R.
eapply r_get_rhs_val => lg.
eapply (r_put_rhs_raw _ _ _ (slh_sign_pre c.+1 c.+1)).
{ move=> s0 s1 [hp _].
  exact: slh_sign_pre_put_ilog hp. }
apply r_ret.
move=> s0 s1 hp.
by split.
Qed.

(** The terminal check after the endpoint's done flag is set: the ITSR game
    still has to be finished. *)
Definition slh_check_mid : precond := fun '(s0, s1) =>
  heap_ignore slh_itsr_locations (s0, s1) /\
  get_heap s1 itsr.itsr_done_loc = false /\
  get_heap s1 slh_done_loc = true /\
  (get_heap s1 itsr.itsr_count_loc <= get_heap s1 slh_count_loc)%nat.

Lemma slh_check_mid_put s0 s1 d :
  slh_pre_done d (s0, s1) -> d = false ->
  slh_check_mid (set_heap s0 slh_done_loc true, set_heap s1 slh_done_loc true).
Proof.
move=> [hi hd1] hdf.
have [hig [hid hic]] := slh_cover_inv_elim _ _ hi.
split; first exact: put_pre_cond_heap_ignore.
split; first by rewrite get_set_heap_neq // hid hd1 hdf.
split; first by rewrite get_set_heap_eq.
by rewrite !get_set_heap_neq.
Qed.

Lemma slh_check_mid_final s0 s1 :
  slh_check_mid (s0, s1) ->
  slh_cover_inv (s0, set_heap s1 itsr.itsr_done_loc true).
Proof.
move=> [hig [hid [hd hic]]].
apply: slh_cover_inv_intro.
- apply: heap_ignore_set_r => //.
  by rewrite /slh_itsr_locations !domm_set domm0 !in_fset1U !in_fset0.
- by rewrite get_set_heap_eq get_set_heap_neq.
- by rewrite !get_set_heap_neq.
Qed.

(** The cached randomizer step of a signing attempt. *)
Lemma slh_sign_tail_perfect q_s c keys pk cm random :
  (c < q_s)%nat ->
  ⊢ ⦃ slh_sign_pre c c.+1 ⦄
    (table ← get slh_randomizers_loc ;;
     R ← (match getm table (false, random ++ slh_frame cm) with
          | Some R => ret R
          | None =>
              R ← slh_ideal_fresh pk cm ;;
              #put slh_randomizers_loc :=
                setm table (false, random ++ slh_frame cm) R ;;
              ret R
          end) ;;
     ret (Some (slh_model_sign keys pk cm R))) ≈
    (table ← get slh_randomizers_loc ;;
     R ← (match getm table (false, random ++ slh_frame cm) with
          | Some R => ret R
          | None =>
              R ← slh_cover_fresh q_s pk cm ;;
              #put slh_randomizers_loc :=
                setm table (false, random ++ slh_frame cm) R ;;
              ret R
          end) ;;
     ret (Some (slh_model_sign keys pk cm R)))
  ⦃ fun '(a, s0) '(b, s1) => a = b /\ slh_cover_inv (s0, s1) ⦄.
Proof.
move=> hc.
eapply r_get_sync_pre.
{ move=> s0 s1 hp.
  exact: (slh_sign_pre_get s0 s1 _ _ slh_randomizers_loc ltac:(by []) hp). }
move=> table.
case htab: (getm table (false, random ++ slh_frame cm)) => [R|].
- apply r_ret.
  move=> s0 s1 hp.
  split; first by [].
  exact: slh_sign_pre_to_inv (leqnSn c) hp.
- eapply (r_bind _ _ _ _ _ (fun '(a, s0) '(b, s1) =>
    a = b /\ slh_sign_pre c.+1 c.+1 (s0, s1))).
  + eapply (r_bind _ _ _ _ _ (fun '(a, s0) '(b, s1) =>
      a = b /\ slh_sign_pre c.+1 c.+1 (s0, s1))).
    * exact: (slh_fresh_perfect q_s c _ _ hc).
    * move=> R0 R1.
      apply rpre_hypothesis_rule => s0 s1 [-> hp].
      eapply (r_put_sync_inv _ _ _ (slh_sign_pre c.+1 c.+1)).
      { move=> t0 t1 [e0 e1].
        simpl in e0, e1.
        subst.
        exact: slh_sign_pre_put_table hp. }
      apply r_ret.
      move=> t0 t1 hp'.
      by split.
  + move=> a0 a1.
    apply rpre_hypothesis_rule => s0 s1 [-> hp].
    apply r_ret.
    move=> t0 t1 [e0 e1].
    simpl in e0, e1.
    subst.
    split; first by [].
    exact: slh_sign_pre_to_inv (leqnn c.+1) hp.
Qed.

Section Accept.
Context (acc : slh_acc_fn).

(** The ideal-key endpoint with a given acceptance of the forgery. *)
Definition slh_acc_check_body (candidate : slh_message * slh_signature) :
    raw_code 'bool :=
  st ← getSome slh_state_loc ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  log ← get slh_log_loc ;;
  #put slh_done_loc := true ;;
  ret (acc st log candidate).

Definition slh_acc_game (hedged : bool) (q_s : nat) : game slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_gen_body };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_sign_body hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_acc_check_body c }
].
ssprove_valid.
all: unfold slh_gen_body, slh_sign_body, slh_acc_check_body, slh_randomizer.
all: ssprove_valid.
exact: slh_sample_keys_valid.
Defined.

Lemma slh_cover_ideal_perfect hedged q_s :
  perfect slh_interface
    (slh_acc_game hedged q_s)
    (slh_cover_game acc hedged q_s (fun a w => a)).
Proof.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ slh_cover_inv).
- unfold slh_cover_inv; ssprove_invariant.
  + by [].
  + by [].
simplify_eq_rel arg.
- (* GEN *)
  rewrite /slh_gen_body.
  ssprove_sync.
  + move=> s0 s1 hi.
    unfold slh_cover_inv in hi.
    destruct hi as [[hig _] _].
    apply: hig.
    by rewrite /slh_itsr_locations !domm_set domm0 !in_fset1U !in_fset0.
  move=> a.
  ssprove_sync.
  move=> ha.
  ssprove_sync.
  + apply: slh_cover_inv_get.
    apply: slh_itsr_locs_key.
    by [].
  move=> d.
  ssprove_sync.
  move=> hd.
  eapply r_scheme_bind; [exact _|].
  move=> pp.
  eapply r_scheme_bind; [exact _|].
  move=> keys.
  ssprove_sync.
  + unfold slh_cover_inv.
    repeat apply put_pre_cond_conj.
    * apply put_pre_cond_heap_ignore.
    * apply put_pre_cond_rel_app.
      by [].
    * apply put_pre_cond_rel_app.
      by [].
  apply r_ret.
  move=> s0 s1 h.
  by split.
- (* SIGN *)
  rewrite slh_sign_body_with /slh_sign_with.
  eapply r_get_sync_pre.
  { move=> s0 s1 hi.
    exact: (slh_cover_inv_get slh_state_loc
      ltac:(apply: slh_itsr_locs_key; by []) s0 s1 hi). }
  move=> v.
  eapply r_assertD_same => hv.
  eapply r_get_sync_inv.
  { move=> s0 s1 hi.
    exact: (slh_cover_inv_get slh_done_loc
      ltac:(apply: slh_itsr_locs_key; by []) s0 s1 hi). }
  move=> d.
  eapply r_assertD_same => hd.
  eapply (rpre_weaken_rule (slh_pre_done d)); last first.
  { move=> s0 s1 [hi [_ hs1]].
    by split. }
  eapply r_get_sync_inv.
  { move=> s0 s1 hp.
    exact: (slh_pre_done_get _ s0 s1 slh_count_loc ltac:(by []) hp). }
  move=> c.
  eapply r_assertD_same => hc.
  eapply (r_put_sync_inv _ _ _ (slh_sign_pre c c.+1)).
  { move=> s0 s1 [[hi hd1] [hc0 hc1]].
    have hdf : d = false := negPf hd.
    apply: slh_sign_pre_put_count.
    apply: slh_sign_pre_of_inv hi _ hc1.
    by rewrite hd1 hdf. }
  eapply r_get_sync_pre.
  { move=> s0 s1 hp.
    exact: (slh_sign_pre_get s0 s1 _ _ slh_log_loc ltac:(by []) hp). }
  move=> lg.
  eapply (r_put_sync_inv _ _ _ (slh_sign_pre c c.+1)).
  { move=> s0 s1 hp.
    exact: slh_sign_pre_put_log hp. }
  case hval: (slh_message_valid arg); last first.
  { apply r_ret.
    move=> s0 s1 hp.
    split; first by [].
    exact: slh_sign_pre_to_inv (leqnSn c) hp. }
  case: hedged.
  + (* hedged: the signing randomness is sampled *)
    eapply r_scheme_bind; [exact _|].
    move=> random.
    exact: slh_sign_tail_perfect.
  + (* deterministic *)
    exact: slh_sign_tail_perfect.
- (* CHECK *)
  rewrite /slh_acc_check_body /slh_cover_check_body.
  eapply r_get_sync_pre.
  { move=> s0 s1 hi.
    exact: (slh_cover_inv_get slh_state_loc
      ltac:(apply: slh_itsr_locs_key; by []) s0 s1 hi). }
  move=> v.
  eapply r_assertD_same => hv.
  eapply r_get_sync_inv.
  { move=> s0 s1 hi.
    exact: (slh_cover_inv_get slh_done_loc
      ltac:(apply: slh_itsr_locs_key; by []) s0 s1 hi). }
  move=> d.
  eapply r_assertD_same => hd.
  eapply (rpre_weaken_rule (slh_pre_done d)); last first.
  { move=> s0 s1 [hi [_ hs1]].
    by split. }
  eapply r_get_sync_pre.
  { move=> s0 s1 hp.
    exact: (slh_pre_done_get _ s0 s1 slh_log_loc ltac:(by []) hp). }
  move=> lg.
  eapply (r_put_sync_inv _ _ _ slh_check_mid).
  { move=> s0 s1 hp.
    exact: slh_check_mid_put hp (negPf hd). }
  eapply r_get_rhs_val => idn.
  eapply r_assertD_rhs_pre.
  { move=> s0 s1 [[_ [hid _]] hx].
    by rewrite -hx hid. }
  move=> hidn.
  eapply (r_put_rhs_raw _ _ _ slh_cover_inv).
  { move=> s0 s1 [hp _].
    exact: slh_check_mid_final hp. }
  eapply r_get_rhs_val => il.
  apply r_ret.
  move=> s0 s1 [hp _].
  split; first by [].
  exact: hp.
Qed.

End Accept.
