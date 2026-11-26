(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_gen

    Key generation of the simulation. The endpoint samples the public seed,
    then the WOTS secrets, then the FORS secrets. The game samples the public
    seed and the FORS secrets at the query, the simulator the WOTS secrets
    after the reveal. Swapping the independent samples relates the two. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules toolkit.sampler_eq toolkit.probability games.open_pre
  games.uniform_seq.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss bridge.model games bridge.table
  fors.coverage fors.cover fors.sim_keys fors.sim_data fors.sim_sign
  fors.sim_sample fors.sim fors.sim_inv.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_wots_sched slh_fors_sched slh_fors_ts slh_secret_schedule.

(** The bodies of the game's query and reveal, as code. *)
Definition fors_oquery_body : raw_code ('list (th_N sim_T)) :=
  done ← get open_pre.done_loc ;; #assert ~~ done ;;
  initialized ← get open_pre.initialized_loc ;; #assert ~~ initialized ;;
  revealed ← get open_pre.revealed_loc ;; #assert ~~ revealed ;;
  #assert (size slh_fors_ts <= sim_p)%nat ;;
  #assert uniq slh_fors_ts ;;
  #assert all slh_fors_leaf_class slh_fors_ts ;;
  pp ← open_pre.get_pp sim_T ;;
  xs ← sample_seq open_pre.node_sampler (size slh_fors_ts) ;;
  #put open_pre.targets_loc := xs ;;
  #put open_pre.initialized_loc := true ;;
  ret [seq th_eval sim_T pp tx.1 (shrincs_fors_dspr_encode tx.2)
        | tx <- zip slh_fors_ts xs].

Definition fors_oreveal_body : raw_code (th_PP sim_T) :=
  done ← get open_pre.done_loc ;; #assert ~~ done ;;
  initialized ← get open_pre.initialized_loc ;; #assert initialized ;;
  pp ← getSome (open_pre.pp_loc sim_T) ;;
  #put open_pre.revealed_loc := true ;;
  ret pp.

Lemma fors_oquery_resolve :
  resolve (fors_open_pre true) sim_oquery_sig tt = fors_oquery_body.
Proof. by rewrite /fors_open_pre /resolve /= coerce_kleisliE. Qed.

Lemma fors_oreveal_resolve :
  resolve (fors_open_pre true) sim_oreveal_sig tt = fors_oreveal_body.
Proof. by rewrite /fors_open_pre /resolve /= coerce_kleisliE. Qed.

Lemma sim_gen_tail_link ys pp :
  code_link (sim_gen_tail ys pp) (fors_open_pre true) = sim_gen_tail ys pp.
Proof.
have hv : ValidCode sim_locations [interface] (sim_gen_tail ys pp).
{ rewrite /sim_gen_tail.
  ssprove_valid.
  exact: sample_seq_valid. }
exact: (code_link_scheme sim_locations _ _ _ hv).
Qed.

Lemma bind_ext {A B : choiceType} (c : raw_code A) (k k' : A -> raw_code B) :
  (forall x, k x = k' x) -> bind c k = bind c k'.
Proof.
by move=> h; have -> : k = k' by apply: boolp.funext.
Qed.

Lemma sim_gen_link_eq :
  code_link
    (ys ← opr sim_oquery_sig tt (fun y => ret y) ;;
     pp ← opr sim_oreveal_sig tt (fun y => ret y) ;;
     sim_gen_tail ys pp)
    (fors_open_pre true)
  = (ys ← fors_oquery_body ;;
     pp ← fors_oreveal_body ;;
     sim_gen_tail ys pp).
Proof.
cbn [bind code_link].
rewrite fors_oquery_resolve.
apply: bind_ext => ys.
rewrite fors_oreveal_resolve.
apply: bind_ext => pp.
exact: sim_gen_tail_link.
Qed.

Lemma code_link_getr {A : choiceType} (l : Location) (k : l -> raw_code A)
    (G : raw_package) :
  code_link (getr l k) G = getr l (fun x => code_link (k x) G).
Proof. reflexivity. Qed.

Lemma code_link_putr {A : choiceType} (l : Location) (v : l) (k : raw_code A)
    (G : raw_package) :
  code_link (putr l v k) G = putr l v (code_link k G).
Proof. reflexivity. Qed.

Lemma slh_cover_gen_resolve acc hedged q_s f :
  resolve (slh_cover_game acc hedged q_s f)
    (mkopsig slh_GEN 'unit slh_public_key) tt = slh_gen_body.
Proof. by rewrite /slh_cover_game /resolve /= coerce_kleisliE. Qed.

Lemma slh_sim_gen_resolve hedged q_s :
  resolve (slh_sim hedged q_s)
    (mkopsig slh_GEN 'unit slh_public_key) tt = sim_gen_body.
Proof. by rewrite /slh_sim /resolve /= coerce_kleisliE. Qed.

(** The key table of the endpoint and the WOTS table agree on the WOTS
    secrets, hence on the root. *)
Lemma slh_wots_secrets_keys kW xs pp :
  size kW = size slh_wots_sched ->
  shrincs_slh_wots_secrets shrincs_slh_table pp (slh_keys kW xs) =
  shrincs_slh_wots_secrets shrincs_slh_table pp (slh_fill slh_wots_sched kW).
Proof.
move=> hkw.
apply: boolp.funext => a.
apply: eq_from_tnth => i.
rewrite !tnth_mktuple.
rewrite /slh_keys.
have hn : shrincs_slh_wots_prf_address a i \notin slh_fors_sched.
{ apply/negP => hf.
  have := slh_fors_sched_tag _ hf.
  by []. }
cbv [slh_prf shrincs_slh_table].
rewrite (slh_fill_cat_left _ _ _ _ _ (esym hkw) hn).
reflexivity.
Qed.

Lemma slh_model_root_keys kW xs pp :
  size kW = size slh_wots_sched ->
  slh_model_root pp (slh_keys kW xs) =
  slh_model_root pp (slh_fill slh_wots_sched kW).
Proof.
move=> hkw.
rewrite /slh_model_root /shrincs_slh_xmss_node /shrincs_slh_xmss_leaf.
by rewrite (slh_wots_secrets_keys kW xs pp hkw).
Qed.

(** The sizes of the sampled lists, handed to the continuation. *)
Lemma r_sample_seq_size_gen {A B : choice_type} (d : dist A) (n : nat)
    (pre : precond) (post : postcond B B)
    (k0 k1 : chList A -> raw_code B) :
  (forall xs : seq A, size xs = n -> ⊢ ⦃ pre ⦄ k0 xs ≈ k1 xs ⦃ post ⦄) ->
  ⊢ ⦃ pre ⦄
    xs ← sample_seq d n ;; k0 xs ≈ xs ← sample_seq d n ;; k1 xs
  ⦃ post ⦄.
Proof.
elim: n k0 k1 => [|n IH] k0 k1 hk /=.
- exact: (hk [::] erefl).
- rewrite !bind_assoc.
  eapply r_scheme_bind; first exact: (prog_valid d).
  move=> x.
  rewrite !bind_assoc.
  apply: IH => xs hxs.
  apply: (hk (x :: xs)).
  by rewrite /= hxs.
Qed.

(** A sampler of the distribution of [sample_seq d n] on the right
    hands the size of the sample. *)
Lemma r_sampler_eq_seq {A B : choice_type} (c2 : raw_code (chList A))
    (d : dist A) (n : nat) (k1 k2 : chList A -> raw_code B)
    (pre : precond) (post : postcond B B) :
  ValidCode emptym [interface] c2 ->
  Pr_fst c2 = Pr_fst (sample_seq d n) ->
  (forall xs : seq A, size xs = n -> ⊢ ⦃ pre ⦄ k1 xs ≈ k2 xs ⦃ post ⦄) ->
  ⊢ ⦃ pre ⦄ x ← sample_seq d n ;; k1 x ≈ x ← c2 ;; k2 x ⦃ post ⦄.
Proof.
move=> h2 he hk.
apply: r_pr_code_rhs.
- move=> h0 hh _.
  exact: (Pr_code_sampler_eq c2 (sample_seq d n) k2 hh h2
    (sample_seq_valid d emptym [interface] n) he).
- exact: (r_sample_seq_size_gen d n pre post k1 k2 hk).
Qed.

Lemma bind_ret_map {A B C : choiceType} (c : raw_code A) (f : A -> B)
    (K : B -> raw_code C) :
  bind (bind c (fun a => ret (f a))) K = bind c (fun a => K (f a)).
Proof.
rewrite bind_assoc.
by apply: bind_ext => a.
Qed.

Lemma sim_gen_lhs_eq pp :
  (x ← sample_seq (dBytes 16) (size slh_wots_sched) ;;
   keys ← (xs ← sample_seq (dBytes 16) (size slh_fors_sched) ;;
           ret (slh_keys x xs)) ;;
   #put slh_state_loc := Some (keys, (pp, slh_model_root pp keys)) ;;
   ret (pp, slh_model_root pp keys))
  = (x ← sample_seq (dBytes 16) (size slh_wots_sched) ;;
     xs ← sample_seq (dBytes 16) (size slh_fors_sched) ;;
     #put slh_state_loc :=
       Some (slh_keys x xs, (pp, slh_model_root pp (slh_keys x xs))) ;;
     ret (pp, slh_model_root pp (slh_keys x xs))).
Proof.
apply: bind_ext => x.
exact: (bind_ret_map _ (slh_keys x) _).
Qed.

Lemma assert_true (A : choice_type) (b : bool) (k : raw_code A) :
  b = true -> (#assert b ;; k) = k.
Proof. by move=> ->. Qed.

(** Key generation preserves the invariant. The sampled and the committed
    values enter as variables, so that no hash evaluation is exposed. *)
Lemma sim_inv_gen h0 h1 pp kW xs ys keys rK rW :
  sim_inv (h0, h1) ->
  get_heap h0 slh_state_loc = None ->
  size kW = size slh_wots_sched ->
  size xs = size slh_fors_sched ->
  keys = slh_keys kW xs ->
  ys = [seq th_eval sim_T pp tx.1 (shrincs_fors_dspr_encode tx.2)
         | tx <- zip slh_fors_ts xs] ->
  rK = slh_model_root pp keys ->
  rW = slh_model_root pp (slh_fill slh_wots_sched kW) ->
  sim_inv
    (set_heap h0 slh_state_loc (Some (keys, (pp, rK))),
     set_heap
       (set_heap (set_heap (set_heap
          (set_heap h1 (open_pre.pp_loc sim_T) (Some pp))
          open_pre.targets_loc xs) open_pre.initialized_loc true)
          open_pre.revealed_loc true)
       sim_state_loc (Some (kW, (ys, (pp, rW))))).
Proof.
move=> hpre hL hkW hxs hkeys hys hrK hrW.
move: (hpre) => hpre'.
rewrite /sim_inv in hpre'.
case: hpre' => [hig [hlog [hcnt [hdone [hrand [hilog [hic [hid hmatch]]]]]]]].
rewrite hL in hmatch.
have hm : sim_none h1 /\ get_heap h0 slh_randomizers_loc = emptym /\
    get_heap h0 slh_itsr_log_loc = [::] := hmatch.
case: hm => [hn [hrt hil]].
case: hn => [hs0 [hp0 [hi0 [ht0 [ho0 [hr0 hd0]]]]]].
have e1 : fhas sim_private slh_state_loc by rewrite /sim_private; fmap_solve.
have e9 : fhas sim_private sim_state_loc by rewrite /sim_private; fmap_solve.
have e10 : fhas sim_private (open_pre.pp_loc sim_T)
  by rewrite /sim_private; fmap_solve.
have e11 : fhas sim_private open_pre.initialized_loc
  by rewrite /sim_private; fmap_solve.
have e12 : fhas sim_private open_pre.targets_loc
  by rewrite /sim_private; fmap_solve.
have e14 : fhas sim_private open_pre.revealed_loc
  by rewrite /sim_private; fmap_solve.
rewrite /sim_inv.
split.
- (* the ignored locations are untouched *)
  apply: heap_ignore_set_l; first exact: fhas_in e1.
  apply: heap_ignore_set_r; first exact: fhas_in e9.
  apply: heap_ignore_set_r; first exact: fhas_in e14.
  apply: heap_ignore_set_r; first exact: fhas_in e11.
  apply: heap_ignore_set_r; first exact: fhas_in e12.
  apply: heap_ignore_set_r; first exact: fhas_in e10.
  exact: hig.
- have gT : get_heap
    (set_heap
       (set_heap (set_heap (set_heap
          (set_heap h1 (open_pre.pp_loc sim_T) (Some pp))
          open_pre.targets_loc xs) open_pre.initialized_loc true)
          open_pre.revealed_loc true)
       sim_state_loc (Some (kW, (ys, (pp, rW)))))
    open_pre.targets_loc = xs.
  { do 3 (rewrite get_set_heap_neq; first by []).
    by rewrite get_set_heap_eq. }
  split.
  { repeat (rewrite get_set_heap_neq; first by []).
    exact: hlog. }
  split.
  { repeat (rewrite get_set_heap_neq; first by []).
    exact: hcnt. }
  split.
  { repeat (rewrite get_set_heap_neq; first by []).
    exact: hdone. }
  split.
  { repeat (rewrite get_set_heap_neq; first by []).
    exact: hrand. }
  split.
  { repeat (rewrite get_set_heap_neq; first by []).
    exact: hilog. }
  split.
  { repeat (rewrite get_set_heap_neq; first by []).
    exact: hic. }
  split.
  { repeat (rewrite get_set_heap_neq; first by []).
    exact: hid. }
  rewrite get_set_heap_eq.
  rewrite /sim_some.
  rewrite get_set_heap_eq.
  have gP : get_heap
    (set_heap
       (set_heap (set_heap (set_heap
          (set_heap h1 (open_pre.pp_loc sim_T) (Some pp))
          open_pre.targets_loc xs) open_pre.initialized_loc true)
          open_pre.revealed_loc true)
       sim_state_loc (Some (kW, (ys, (pp, rW)))))
    (open_pre.pp_loc sim_T) = Some pp.
  { do 4 (rewrite get_set_heap_neq; first by []).
    by rewrite get_set_heap_eq. }
  have gI : get_heap
    (set_heap
       (set_heap (set_heap (set_heap
          (set_heap h1 (open_pre.pp_loc sim_T) (Some pp))
          open_pre.targets_loc xs) open_pre.initialized_loc true)
          open_pre.revealed_loc true)
       sim_state_loc (Some (kW, (ys, (pp, rW)))))
    open_pre.initialized_loc = true.
  { do 2 (rewrite get_set_heap_neq; first by []).
    by rewrite get_set_heap_eq. }
  have gR : get_heap
    (set_heap
       (set_heap (set_heap (set_heap
          (set_heap h1 (open_pre.pp_loc sim_T) (Some pp))
          open_pre.targets_loc xs) open_pre.initialized_loc true)
          open_pre.revealed_loc true)
       sim_state_loc (Some (kW, (ys, (pp, rW)))))
    open_pre.revealed_loc = true.
  { rewrite get_set_heap_neq; first by [].
    by rewrite get_set_heap_eq. }
  have gD : get_heap
    (set_heap
       (set_heap (set_heap (set_heap
          (set_heap h1 (open_pre.pp_loc sim_T) (Some pp))
          open_pre.targets_loc xs) open_pre.initialized_loc true)
          open_pre.revealed_loc true)
       sim_state_loc (Some (kW, (ys, (pp, rW)))))
    open_pre.done_loc = false.
  { do 5 (rewrite get_set_heap_neq; first by []).
    exact: hd0. }
  have gO : get_heap
    (set_heap
       (set_heap (set_heap (set_heap
          (set_heap h1 (open_pre.pp_loc sim_T) (Some pp))
          open_pre.targets_loc xs) open_pre.initialized_loc true)
          open_pre.revealed_loc true)
       sim_state_loc (Some (kW, (ys, (pp, rW)))))
    open_pre.opened_loc = [::].
  { do 5 (rewrite get_set_heap_neq; first by []).
    exact: ho0. }
  have gL : get_heap
    (set_heap h0 slh_state_loc (Some (keys, (pp, rK)))) slh_itsr_log_loc =
    get_heap h0 slh_itsr_log_loc.
  { rewrite get_set_heap_neq; first by [].
    by []. }
  have gM : get_heap
    (set_heap h0 slh_state_loc (Some (keys, (pp, rK)))) slh_randomizers_loc =
    emptym.
  { rewrite get_set_heap_neq; first by [].
    exact: hrt. }
  rewrite gT gP gI gR gD gO gL gM hil.
  refine (conj _ (conj hkeys (conj hkW (conj hxs (conj hys
    (conj erefl (conj erefl (conj erefl (conj erefl
    (conj hrK (conj _ _))))))))))).
  - by rewrite hrW hrK hkeys (slh_model_root_keys kW xs pp hkW).
  - by move=> x hx; rewrite in_nil in hx.
  - split; first by move=> key R hh; rewrite emptymE in hh.
    by move=> e he; rewrite in_nil in he.
Qed.

Section Gen.
Context (acc : slh_acc_fn).
Lemma r_sim_gen hedged q_s f :
  ⊢ ⦃ fun '(h0, h1) => sim_inv (h0, h1) ⦄
    resolve (slh_cover_game acc hedged q_s f)
      (mkopsig slh_GEN 'unit slh_public_key) tt
  ≈ resolve (link (slh_sim hedged q_s) (fors_open_pre true))
      (mkopsig slh_GEN 'unit slh_public_key) tt
  ⦃ fun '(x, h0) '(y, h1) => x = y /\ sim_inv (h0, h1) ⦄.
Proof.
rewrite slh_cover_gen_resolve resolve_link slh_sim_gen_resolve.
rewrite /slh_gen_body /sim_gen_body.
rewrite code_link_getr.
eapply r_get_remember_lhs => stL.
eapply r_get_remember_rhs => stR.
apply rpre_hypothesis_rule => h0 h1 [[hpre hL] hR].
move: (hpre) => hpre'.
rewrite /sim_inv in hpre'.
case: hpre' => [hig [hlog [hcnt [hdone [hrand [hilog [hic [hid hmatch]]]]]]]].
rewrite /rem_lhs /= in hL.
rewrite /rem_rhs /= in hR.
case: stL hL => [[keysL pkL]|] hL.
- (* the endpoint is generated: both sides abort *)
  rewrite hL in hmatch.
  rewrite /sim_some hR in hmatch.
  case: stR hR hmatch => [stR|] hR hmatch; last by case: hmatch.
  rewrite code_link_assertD.
  eapply r_assertD; first (move=> s _; reflexivity).
  move=> e0 e1.
  by discriminate e0.
- (* fresh state on both sides *)
  rewrite hL in hmatch.
  have hnone : sim_none h1 := hmatch.1.
  have hR' : stR = None.
  { by case: hnone => hsn _; rewrite -hR hsn. }
  rewrite hR'.
  rewrite code_link_assertD.
  eapply r_assertD; first (move=> s _; reflexivity).
  move=> e0 e1.
  eapply (rpre_weaken_rule (fun '(a, b) => a = h0 /\ b = h1));
    last by move=> a b [/= -> ->].
  rewrite code_link_getr.
  eapply (r_get_rhs_known _ (get_heap h1 slh_done_loc)
    (fun '(a, b) => a = h0 /\ b = h1)); first by move=> a b [_ ->].
  eapply (@r_get_remember_lhs _ _ slh_done_loc _ _
    (fun s => s.1 = h0 /\ s.2 = h1)) => dL.
  apply rpre_hypothesis_rule => g0 g1 [[e0' e1'] hl].
  simpl in e0', e1'.
  subst g0 g1.
  rewrite /rem_lhs /= in hl.
  rewrite code_link_assertD.
  eapply r_assertD; first (move=> s _; rewrite -hdone -hl; reflexivity).
  move=> a0 a1.
  rewrite sim_gen_link_eq.
  case: hnone => [hs0 [hp0 [hi0 [ht0 [ho0 [hr0 hd0]]]]]].
  rewrite slh_secret_schedule_split slh_sample_keys_split.
  rewrite /fors_oquery_body.
  eapply (rpre_weaken_rule (fun '(a, b) => a = h0 /\ b = h1));
    last by move=> a b [/= -> ->].
  eapply (r_get_bind_rhs open_pre.done_loc (get_heap h1 open_pre.done_loc)
    (fun '(a, b) => a = h0 /\ b = h1)); first by move=> a b [_ ->].
  rewrite hd0 (assert_true _ (~~ false) _ erefl).
  eapply (r_get_bind_rhs open_pre.initialized_loc
    (get_heap h1 open_pre.initialized_loc)
    (fun '(a, b) => a = h0 /\ b = h1)); first by move=> a b [_ ->].
  rewrite hi0 (assert_true _ (~~ false) _ erefl).
  eapply (r_get_bind_rhs open_pre.revealed_loc
    (get_heap h1 open_pre.revealed_loc)
    (fun '(a, b) => a = h0 /\ b = h1)); first by move=> a b [_ ->].
  rewrite hr0 (assert_true _ (~~ false) _ erefl).
  rewrite (assert_true _ _ _ slh_fors_ts_budget).
  rewrite (assert_true _ _ _ slh_fors_ts_uniq).
  rewrite (assert_true _ _ _ slh_fors_ts_class).
  rewrite /open_pre.get_pp.
  eapply (r_get_bind_rhs (open_pre.pp_loc sim_T) None
    (fun '(a, b) => a = h0 /\ b = h1)); first by move=> a b [_ ->].
  cbv iota.
  fold @bind.
  rewrite bind_assoc.
  rewrite bind_assoc.
  eapply r_sampler_eq.
  - exact: (prog_valid (dBytes 16)).
  - exact: (prog_valid (th_dPP sim_T)).
  - by [].
  - move=> pp.
    rewrite bind_assoc.
    rewrite /fors_oreveal_body /sim_gen_tail.
    rewrite sim_gen_lhs_eq.
    eapply r_transL.
    + eapply (r_swap_scheme_scheme _ _ _
        (sample_seq_valid (dBytes 16) emptym [interface] _)
        (sample_seq_valid (dBytes 16) emptym [interface] _)).
    + have hpr : forall n m, n = m ->
        Pr_fst (sample_seq (dBytes 16) n) =
        Pr_fst (sample_seq open_pre.node_sampler m).
      { by move=> n m ->; exact: Pr_fst_seq_dBytes_node. }
      eapply (r_put_bind_rhs (open_pre.pp_loc sim_T) (Some pp)
        (fun '(a, b) => a = h0 /\ b = h1)
        (fun '(a, b) => a = h0 /\
           b = set_heap h1 (open_pre.pp_loc sim_T) (Some pp))).
      { by move=> a b [-> ->]. }
      cbn [bind].
      rewrite (bind_assoc (sample_seq open_pre.node_sampler (size slh_fors_ts))).
      eapply r_sampler_eq_seq.
      * exact: (sample_seq_valid open_pre.node_sampler emptym [interface] _).
      * exact: (esym (hpr _ _ (esym slh_fors_ts_size_sched))).
      * move=> xs hxs.
        eapply (r_put2_bind_rhs open_pre.targets_loc xs
          open_pre.initialized_loc true
          (fun '(a, b) => a = h0 /\
             b = set_heap h1 (open_pre.pp_loc sim_T) (Some pp))
          (fun '(a, b) => a = h0 /\
             b = set_heap (set_heap (set_heap h1 (open_pre.pp_loc sim_T)
               (Some pp)) open_pre.targets_loc xs)
               open_pre.initialized_loc true)).
        { by move=> a b [-> ->]. }
        cbn [bind].
        eapply (r_get_bind_rhs open_pre.done_loc false
          (fun '(a, b) => a = h0 /\
             b = set_heap (set_heap (set_heap h1 (open_pre.pp_loc sim_T)
               (Some pp)) open_pre.targets_loc xs)
               open_pre.initialized_loc true)).
        { move=> a b [_ ->].
          by rewrite !get_set_heap_neq. }
        rewrite (assert_true _ (~~ false) _ erefl).
        eapply (r_get_bind_rhs open_pre.initialized_loc true
          (fun '(a, b) => a = h0 /\
             b = set_heap (set_heap (set_heap h1 (open_pre.pp_loc sim_T)
               (Some pp)) open_pre.targets_loc xs)
               open_pre.initialized_loc true)).
        { move=> a b [_ ->].
          by rewrite get_set_heap_eq. }
        rewrite (assert_true _ (~~ false) _ erefl).
        eapply (r_get_bind_rhs (open_pre.pp_loc sim_T) (Some pp)
          (fun '(a, b) => a = h0 /\
             b = set_heap (set_heap (set_heap h1 (open_pre.pp_loc sim_T)
               (Some pp)) open_pre.targets_loc xs)
               open_pre.initialized_loc true)).
        { move=> a b [_ ->].
          rewrite get_set_heap_neq // get_set_heap_neq //.
          by rewrite get_set_heap_eq. }
        eapply (r_bind_assertD_rhs (isSome (Some pp))
          (fun '(a, b) => a = h0 /\
             b = set_heap (set_heap (set_heap h1 (open_pre.pp_loc sim_T)
               (Some pp)) open_pre.targets_loc xs)
               open_pre.initialized_loc true)); first by [].
        move=> e.
        eapply (r_put_bind_rhs open_pre.revealed_loc true
          (fun '(a, b) => a = h0 /\
             b = set_heap (set_heap (set_heap h1 (open_pre.pp_loc sim_T)
               (Some pp)) open_pre.targets_loc xs)
               open_pre.initialized_loc true)
          (fun '(a, b) => a = h0 /\
             b = set_heap (set_heap (set_heap (set_heap h1
               (open_pre.pp_loc sim_T) (Some pp)) open_pre.targets_loc xs)
               open_pre.initialized_loc true) open_pre.revealed_loc true)).
        { by move=> a b [-> ->]. }
        cbn [bind getSome].
        set (Hf := set_heap (set_heap (set_heap (set_heap h1
          (open_pre.pp_loc sim_T) (Some pp)) open_pre.targets_loc xs)
          open_pre.initialized_loc true) open_pre.revealed_loc true).
        unshelve eapply (r_sample_seq_size_gen (dBytes 16)
          (size slh_wots_sched) (fun '(a, b) => a = h0 /\ b = Hf)
          _
          (fun kW => #put slh_state_loc := Some
            (slh_keys kW xs, (pp, slh_model_root pp (slh_keys kW xs))) ;;
            ret (pp, slh_model_root pp (slh_keys kW xs)))
          (fun kW => #put sim_state_loc := Some
             (kW, ([seq th_eval sim_T pp tx.1 (shrincs_fors_dspr_encode tx.2)
                   | tx <- zip slh_fors_ts xs],
                (pp, slh_model_root pp (slh_fill slh_wots_sched kW)))) ;;
             ret (pp, slh_model_root pp (slh_fill slh_wots_sched kW)))).
        move=> kW hkW.
        eapply (r_put_lhs slh_state_loc _ _ _ (fun '(a, b) => a = h0 /\ b = Hf)).
        eapply (r_put_rhs sim_state_loc _ _ _
          (set_lhs slh_state_loc _ (fun '(a, b) => a = h0 /\ b = Hf))).
        eapply r_ret => s0 s1 hh.
        split.
        { by rewrite (slh_model_root_keys kW xs pp hkW). }
        case: hh => s1' [[s0' [[e0' e1'] ->]] ->].
        simpl in e0', e1'.
        subst s0' s1'.
        exact: (sim_inv_gen h0 h1 pp kW xs _ _ _ _ hpre hL hkW hxs
          erefl erefl erefl erefl).
Qed.
End Gen.
