(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_bound

    The success of the cover game, on an accepted forgery that no logged
    signature covers, is at most the success of the OpenPRE check at the
    leaf that the simulation picks. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.open_pre games.open_pre_average
  games.open_pre_events games.open_pre_defer games.open_pre_run
  games.open_pre_bound games.tcr_run.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss bridge.model games bridge.table
  fors.coverage fors.cover fors.sim_keys fors.sim_data fors.sim_sign
  fors.sim_sample fors.sim fors.sim_inv fors.sim_gen fors.sim_open
  sampling.th_form fors.leaf_hop fors.classes fors.sim_sign_rel fors.parse
  fors.itsr fors.sim_link model.fors model.hypertree model.signature
  hypertree.forgery bridge.digest bridge.digits bridge.verify instance
  fors.cover_hop fors.sim_final.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Local Opaque slh_wots_sched slh_fors_sched slh_fors_ts slh_secret_schedule
  slh_fors_instance_count expn.

(** The candidate of the OpenPRE reduction, read off the heap. *)
Definition fors_pick_code (cand : slh_message * slh_signature) :
    raw_code ('nat × dspr.node) :=
  st ← get sim_state_loc ;;
  ilog ← get slh_itsr_log_loc ;;
  ret (match st with
       | Some (kW, (ys, pk)) => slh_pick pk cand.1 cand.2 (slh_ilog_slots ilog)
       | None => (0, zeros 16)
       end).

Lemma Pr_code_fors_pick cand h :
  Pr_code (fors_pick_code cand) h = dunit (fors_pick cand h, h).
Proof.
rewrite /fors_pick_code !Pr_code_get Pr_code_ret.
by rewrite /fors_pick.
Qed.

Lemma fors_pick_code_valid cand :
  ValidCode [fmap sim_state_loc; slh_itsr_log_loc] [interface]
    (fors_pick_code cand).
Proof.
rewrite /fors_pick_code.
ssprove_valid.
Qed.

Lemma fors_pick_code_link cand G :
  code_link (fors_pick_code cand) G = fors_pick_code cand.
Proof. exact: (code_link_scheme _ _ _ _ (fors_pick_code_valid cand)). Qed.

(** The OpenPRE check at the picked leaf, after the simulated prefix. *)
Lemma fors_open_prob hedged q_s (c : raw_code (slh_message × slh_signature)) :
  dfst (Pr_code
    (candidate ← code_link
       (cand ← code_link c (slh_sim hedged q_s) ;; fors_pick_code cand)
       (fors_open_pre true) ;;
     open_pre.check_body sim_T shrincs_fors_dspr_encode slh_fors_ts true
       candidate) empty_heap) true =
  \P_[Pr_code (code_link c
        (link (slh_sim hedged q_s) (fors_open_pre true))) empty_heap]
    (fun q => exo_event sim_T shrincs_fors_dspr_encode slh_fors_ts
       (fun s _ => psi_succ sim_T shrincs_fors_dspr_encode s)
       (fors_pick q.1 q.2, q.2)).
Proof.
rewrite (open_pre_success_event sim_T shrincs_fors_dspr_encode
  slh_fors_leaf_class sim_p slh_fors_ts
  (cand ← code_link c (slh_sim hedged q_s) ;; fors_pick_code cand)).
rewrite /runmu.
rewrite code_link_bind code_link_assoc.
have -> : (fun x => code_link (fors_pick_code x) (fors_open_pre true)) =
    fors_pick_code.
{ apply: boolp.funext => x.
  exact: fors_pick_code_link. }
rewrite Pr_code_bind.
under eq_dlet => q do rewrite Pr_code_fors_pick.
exact: (pr_dmargin (exo_event sim_T shrincs_fors_dspr_encode slh_fors_ts
  (fun s _ => psi_succ sim_T shrincs_fors_dspr_encode s))
  (fun q : slh_message * slh_signature * heap => (fors_pick q.1 q.2, q.2))
  (Pr_code (code_link c
    (link (slh_sim hedged q_s) (fors_open_pre true))) empty_heap)).
Qed.

Section Bound.
Context (acc : slh_acc_fn) (hacc : slh_acc_honest acc).

(** The cover event, as the terminal bit of the cover game. *)
Lemma cover_check_event cand h :
  dfst (Pr_code (slh_cover_check_body acc (fun a w => a && ~~ w) cand) h) true =
  (cover_event acc cand h)%:R.
Proof.
rewrite slh_cover_check_dist /cover_event.
case: (slh_check_pair acc h cand) => [r|].
- by rewrite dunit1E; case: (r.1 && ~~ r.2).
- by [].
Qed.

Lemma fors_cover_le hedged q_s LA c (vc : ValidCode LA slh_prefix c) :
  fseparate LA slh_cover_locations ->
  fseparate LA (unionm sim_locations (open_pre.locations sim_T)) ->
  dfst (Pr_code
    (cand ← code_link c
       (slh_cover_game acc hedged q_s (fun a w => a && ~~ w)) ;;
     slh_cover_check_body acc (fun a w => a && ~~ w) cand) empty_heap) true <=
  \P_[Pr_code (code_link c
        (link (slh_sim hedged q_s) (fors_open_pre true))) empty_heap]
    (fun q => exo_event sim_T shrincs_fors_dspr_encode slh_fors_ts
       (fun s _ => psi_succ sim_T shrincs_fors_dspr_encode s)
       (fors_pick q.1 q.2, q.2)).
Proof.
move=> hs0 hs1.
rewrite (run_prob_event _ _ _ empty_heap
  (fun q => cover_event acc q.1 q.2)
  (fun u h => cover_check_event u h)).
have hlink := sim_prefix_link acc hedged q_s (fun a w => a && ~~ w) LA _ c
  vc hs0 hs1.
have heq := pr_eq_events _ _ _ _ _ _ empty_heap empty_heap
  (fun q => cover_event acc q.1 q.2)
  (fun q => fors_event acc q.1 q.2 && boolp.asbool (fors_ready q.2))
  hlink sim_inv_empty.
have hpost : forall x y,
    (fun '(x, h0) '(y, h1) => x = y /\ sim_inv (h0, h1)) x y ->
    (fun q : slh_message * slh_signature * heap =>
       cover_event acc q.1 q.2) x =
    (fun q : slh_message * slh_signature * heap =>
       fors_event acc q.1 q.2 && boolp.asbool (fors_ready q.2)) y.
{ move=> [c0 h0] [c1 h1] [-> hinv] /=.
  have [e1 e2] := cover_event_fors acc h0 h1 c1 hinv.
  rewrite e1 in e2 *.
  case hev: (fors_event acc c1 h1) => //=.
  by rewrite (boolp.asboolT (e2 hev)). }
rewrite (heq hpost).
apply: subset_pr => q hq.
case/andP: hq => hev hrd.
apply: fors_success hacc hev _.
by move: hrd; rewrite boolp.asboolE.
Qed.

End Bound.
