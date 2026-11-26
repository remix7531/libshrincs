(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_query

    The static OpenPRE query coupling, including lazy seed sampling. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_coupling toolkit.relational_rules
  toolkit.sample_seq chain.ud.
From Shrincs Require Import games.
From mathcomp Require Import reals distr.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma r_open_pre_dspr_commit_ready (T : thf)
    (encode : dspr.node -> th_M T) (target_class : th_T T -> bool)
    (p : nat) (ts : seq (th_T T)) b pp xs :
  size xs = size ts -> all target_class ts -> uniq ts -> (size ts <= p)%nat ->
  ⊢ ⦃ fun '(h0, h1) => open_pre_dspr_inv T ts (h0, h1) /\
      get_heap h0 open_pre.initialized_loc = false /\
      get_heap h0 (open_pre.pp_loc T) = Some pp ⦄
    (#put open_pre.targets_loc := xs ;;
     #put open_pre.initialized_loc := true ;;
     ret [seq th_eval T pp tx.1 (encode tx.2) | tx <- zip ts xs])
  ≈ (ys ← code_link (open_pre_dspr.query_targets T (zip ts xs))
       (dspr.DSPR_game T encode target_class p b) ;;
     #put open_pre.targets_loc := xs ;;
     #put open_pre.initialized_loc := true ;;
     ret ys)
  ⦃ fun '(ys, h0) '(zs, h1) => ys = zs /\ open_pre_dspr_inv T ts (h0, h1) ⦄.
Proof.
move=> hxs hc hu hb.
eapply r_pr_code_rhs_state with
  (c1' := ret [seq th_eval T pp tx.1 (encode tx.2) | tx <- zip ts xs])
  (f := fun h => set_heap (set_heap (dspr_commit_batch T (zip ts xs) h)
    open_pre.targets_loc xs) open_pre.initialized_loc true)
  (pre' := fun '(h0, h1) => open_pre_dspr_inv T ts
    (set_heap (set_heap h0 open_pre.targets_loc xs)
      open_pre.initialized_loc true, h1)).
- move=> h0 h1 [hpre [hin hp]].
  have [hw ht hr0 hr1 hd] :=
    open_pre_dspr_inv_uninitialized T ts h0 h1 hpre hin.
  have hseed := hpre.
  do 9 (case: hseed => hseed _).
  case: hseed => _ hseed.
  change (get_heap h0 (open_pre.pp_loc T) =
    get_heap h1 (dspr.pp_loc T)) in hseed.
  have hp' : get_heap h1 (dspr.pp_loc T) = Some pp by rewrite -hseed.
  have hfst : map fst (zip ts xs) = ts by apply: unzip1_zip; rewrite hxs.
  have hlen : size (zip ts xs) = size ts by rewrite size_zip hxs minnn.
  have he :=
    dspr_batch_ready T encode target_class p b (zip ts xs) h1 pp hd hr1 hp'.
  rewrite hw hfst hlen /= in he.
  rewrite Pr_code_bind open_pre_dspr_targets_link (he hc hu hb)
    dlet_unit_ext /= !Pr_code_put !Pr_code_ret.
  reflexivity.
- move=> h0 h1 [hpre [hin hp]].
  apply: (open_pre_dspr_inv_commit T ts xs h0 h1 hpre hin _ hxs).
  by rewrite hp.
- eapply r_put_lhs with (pre := fun '(h0, h1) => open_pre_dspr_inv T ts
    (set_heap (set_heap h0 open_pre.targets_loc xs)
      open_pre.initialized_loc true, h1)).
  apply r_put_lhs.
  apply r_ret.
  move=> h0 h1 [s0 [[s1 [h ->]] ->]].
  by split.
Qed.

Lemma r_open_pre_dspr_commit_sample (T : thf)
    (encode : dspr.node -> th_M T) (target_class : th_T T -> bool)
    (p : nat) (ts : seq (th_T T)) b xs :
  ts != [::] -> size xs = size ts -> all target_class ts ->
  uniq ts -> (size ts <= p)%nat ->
  ⊢ ⦃ fun '(h0, h1) => open_pre_dspr_inv T ts (h0, h1) /\
      get_heap h0 open_pre.initialized_loc = false /\
      get_heap h0 (open_pre.pp_loc T) = None ⦄
    (pp ← th_dPP T ;;
     #put (open_pre.pp_loc T) := Some pp ;;
     #put open_pre.targets_loc := xs ;;
     #put open_pre.initialized_loc := true ;;
     ret [seq th_eval T pp tx.1 (encode tx.2) | tx <- zip ts xs])
  ≈ (ys ← code_link (open_pre_dspr.query_targets T (zip ts xs))
       (dspr.DSPR_game T encode target_class p b) ;;
     #put open_pre.targets_loc := xs ;;
     #put open_pre.initialized_loc := true ;;
     ret ys)
  ⦃ fun '(ys, h0) '(zs, h1) => ys = zs /\ open_pre_dspr_inv T ts (h0, h1) ⦄.
Proof.
move=> hn hxs hc hu hb.
have hfst : map fst (zip ts xs) = ts by apply: unzip1_zip; rewrite hxs.
have hlen : size (zip ts xs) = size ts by rewrite size_zip hxs minnn.
eapply r_pr_code_rhs with (c1' :=
  pp ← th_dPP T ;; #put (dspr.pp_loc T) := Some pp ;;
  ys ← code_link (open_pre_dspr.query_targets T (zip ts xs))
    (dspr.DSPR_game T encode target_class p b) ;;
  #put open_pre.targets_loc := xs ;;
  #put open_pre.initialized_loc := true ;; ret ys).
- move=> h0 h1 [hpre [hin hp]].
  have [hw ht hr0 hr1 hd] :=
    open_pre_dspr_inv_uninitialized T ts h0 h1 hpre hin.
  have hseed := hpre.
  do 9 (case: hseed => hseed _).
  case: hseed => _ hseed.
  change (get_heap h0 (open_pre.pp_loc T) =
    get_heap h1 (dspr.pp_loc T)) in hseed.
  have hp' : get_heap h1 (dspr.pp_loc T) = None by rewrite -hseed.
  have he : Pr_code (code_link (open_pre_dspr.query_targets T (zip ts xs))
      (dspr.DSPR_game T encode target_class p b)) h1 =
    \dlet_(pp <- Pr_fst (th_dPP T))
      dunit ([seq th_eval T pp tx.1 (encode tx.2) | tx <- zip ts xs],
        dspr_commit_batch T (zip ts xs)
          (set_heap h1 (dspr.pp_loc T) (Some pp))).
  { rewrite open_pre_dspr_targets_link.
    case hz: (zip ts xs) => [|[t x] txs].
    - have he0 : size ts = 0%nat by rewrite -hlen hz.
      by move: hn; rewrite (size0nil he0) eqxx.
    - have hs :=
        dspr_batch_sample T encode target_class p b t x txs h1 hd hr1 hp'.
      rewrite -hz hw hfst hlen /= in hs.
      rewrite add0n in hs.
      rewrite -hz.
      exact: hs hc hu hb. }
  rewrite Pr_code_bind he dlet_dlet_ext
    (Pr_code_fst (prog_valid (th_dPP T))).
  apply: eq_dlet => pp.
  rewrite dlet_unit_ext /= Pr_code_put open_pre_dspr_targets_link.
  have hd' : get_heap (set_heap h1 (dspr.pp_loc T) (Some pp))
      dspr.done_loc = false by rewrite get_set_heap_neq.
  have hr' : get_heap (set_heap h1 (dspr.pp_loc T) (Some pp))
      dspr.revealed_loc = false by rewrite get_set_heap_neq.
  have hp'' : get_heap (set_heap h1 (dspr.pp_loc T) (Some pp))
      (dspr.pp_loc T) = Some pp by rewrite get_set_heap_eq.
  have hs := dspr_batch_ready T encode target_class p b (zip ts xs)
    (set_heap h1 (dspr.pp_loc T) (Some pp)) pp hd' hr' hp''.
  rewrite get_set_heap_neq // hw hfst hlen add0n in hs.
  by rewrite !Pr_code_put Pr_code_bind (hs hc hu hb)
    dlet_unit_ext /= !Pr_code_put !Pr_code_ret.
- eapply r_scheme_bind; first exact: prog_valid.
  move=> pp.
  eapply r_put_lhs with (pre := fun '(h0, h1) =>
    open_pre_dspr_inv T ts (h0, h1) /\
    get_heap h0 open_pre.initialized_loc = false /\
    get_heap h0 (open_pre.pp_loc T) = None).
  apply r_put_rhs.
  eapply rpre_weaken_rule.
  + exact: (r_open_pre_dspr_commit_ready T encode target_class p ts b pp xs
      hxs hc hu hb).
  + move=> h0 h1 [s1 [[s0 [[hpre [hin hp]] ->]] ->]].
    split.
    * exact: open_pre_dspr_inv_seed T ts s0 s1 pp hpre hin.
    * split.
      -- by rewrite get_set_heap_neq.
      -- by rewrite get_set_heap_eq.
Qed.

Lemma r_open_pre_dspr_query (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T))
    (ts_nonempty : ts != [::]) b :
  ⊢ ⦃ fun '(h0, h1) => open_pre_dspr_inv T ts (h0, h1) ⦄
    resolve (open_pre.G_open_pre T encode target_class p ts b)
      (mkopsig open_pre.OQUERY 'unit ('list (th_N T))) tt
  ≈ code_link
      (resolve (open_pre_dspr.R_capture T target_class p ts)
        (mkopsig open_pre.OQUERY 'unit ('list (th_N T))) tt)
      (dspr.DSPR_game T encode target_class p b)
  ⦃ fun '(xs, h0) '(ys, h1) =>
      xs = ys /\ open_pre_dspr_inv T ts (h0, h1) ⦄.
Proof.
simplify_linking.
rewrite /open_pre_dspr_inv /open_pre_dspr_private.
eapply @r_get_vs_get_remember_lhs.
- move=> [h0 h1] h.
  do 10 (case: h => h _).
  apply: h.
  by fmap_solve.
- move=> done.
  rewrite code_link_assertD.
  ssprove_sync => hdone.
  cbn [code_link].
  eapply @r_get_vs_get_remember_lhs.
  + move=> [h0 h1] [h _].
    do 10 (case: h => h _).
    apply: h.
    by fmap_solve.
  + move=> initialized.
    rewrite code_link_assertD.
    ssprove_sync => hinitialized.
    cbn [code_link].
    eapply @r_get_vs_get_remember_lhs.
    * move=> [h0 h1] [[h _] _].
      do 10 (case: h => h _).
      apply: h.
      by fmap_solve.
    * move=> revealed.
      rewrite code_link_assertD.
      ssprove_sync => hrevealed.
      rewrite code_link_assertD.
      ssprove_sync => hbudget.
      rewrite code_link_assertD.
      ssprove_sync => huniq.
      rewrite code_link_assertD.
      ssprove_sync => hclass.
      rewrite code_link_bind.
      rewrite (code_link_scheme emptym _ _ _
        (sample_seq_valid open_pre.node_sampler emptym [interface] (size ts))).
      eapply r_get_remember_lhs => ppo.
      have hi0 : initialized = false by apply/negbTE; exact: hinitialized.
      case: ppo => [pp|].
      -- (* Reuse the seed sampled by an earlier evaluation. *)
         cbn [bind].
         eapply r_sample_seq_size => xs hxs.
         rewrite code_link_bind.
         cbn [code_link].
         eapply rpre_weaken_rule.
         ++ exact: (r_open_pre_dspr_commit_ready T encode target_class p ts b
              pp xs hxs hclass huniq hbudget).
         ++ move=> h0 h1 [[[[hpre hd] hi] hr] hp].
            split; first exact: hpre.
            split; last exact: hp.
            change (get_heap h0 open_pre.initialized_loc = initialized) in hi.
            by rewrite hi hi0.
      -- (* Commute independent seed and node sampling. *)
         rewrite bind_assoc.
         eapply r_transL.
         { eapply rsame_head => pp.
           cbn [bind].
           ssprove_swap_rhs 0.
           - apply r_swap_scheme_cmd.
             exact: sample_seq_valid.
           - apply rreflexivity_rule. }
         eapply r_transL.
         { eapply (r_swap_scheme_scheme
             (sample_seq open_pre.node_sampler (size ts)) (th_dPP T)).
           - exact: sample_seq_valid.
           - exact: prog_valid. }
         eapply r_sample_seq_size => xs hxs.
         rewrite code_link_bind.
         cbn [code_link].
         eapply rpre_weaken_rule.
         ++ exact: (r_open_pre_dspr_commit_sample T encode target_class p ts b
              xs ts_nonempty hxs hclass huniq hbudget).
         ++ move=> h0 h1 [[[[hpre hd] hi] hr] hp].
            split; first exact: hpre.
            split; last exact: hp.
            change (get_heap h0 open_pre.initialized_loc = initialized) in hi.
            by rewrite hi hi0.
Qed.
