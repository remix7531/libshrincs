(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.tcr_run

    The terminal of the SM-TCR reduction run as an event on the final
    state of the OpenPRE run. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_terminal games.defer games.open_pre_defer
  games.open_pre_average games.open_pre_events games.tcr_prefix
  toolkit.relational_rules.
From Shrincs Require Import games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Lemma run_prob_event (U : choiceType) (P : raw_code U)
    (Tm : U -> raw_code 'bool) h0 (tev : U * heap -> bool) :
  (forall u h, dfst (Pr_code (Tm u) h) true = (tev (u, h))%:R) ->
  dfst (Pr_code (u ← P ;; Tm u) h0) true = \P_[Pr_code P h0] tev.
Proof.
move=> hT.
rewrite Pr_code_bind dfst_dlet_commut.
rewrite dletE /pr; apply: eq_psum => [[u h]].
by rewrite /= mulrC (hT u h).
Qed.

Section TcrRun.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)).

(** The capture step of the reduction, with the candidate as argument. *)
Definition ocap_code (candidate : nat * dspr.node) :
    raw_code ('nat × 'bool) :=
  done ← get open_pre.done_loc ;; #assert ~~ done ;;
  initialized ← get open_pre.initialized_loc ;; #assert initialized ;;
  revealed ← get open_pre.revealed_loc ;; #assert revealed ;;
  _ ← getSome (open_pre.pp_loc T) ;;
  xs ← get open_pre.targets_loc ;;
  opened ← get open_pre.opened_loc ;;
  #assert candidate.1 \notin opened ;;
  #put open_pre.done_loc := true ;;
  match open_pre.target_at T ts xs candidate.1 with
  | None => ret (candidate.1, true)
  | Some (_, x) => ret (candidate.1, x != candidate.2)
  end.

(** The SM-TCR check of the winning branch, applied to the candidate. *)
Definition tcr_check_code (candidate : nat * dspr.node) : raw_code 'bool :=
  revealed ← get smtcr.tcr_rev_loc ;;
  #assert revealed ;;
  tgts ← get (smtcr.tcr_tgts_loc T) ;;
  match getm tgts candidate.1 with
  | Some (t0, m0) =>
      ppo ← get (smtcr.tcr_pp_loc T) ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None => pp ← th_dPP T ;; #put (smtcr.tcr_pp_loc T) := Some pp ;; ret pp
           end ;;
      ret ((encode candidate.2 != m0) &&
        (th_eval T pp t0 (encode candidate.2) == th_eval T pp t0 m0))
  | None => ret false
  end.

Definition tcr_term (candidate : nat * dspr.node) : raw_code 'bool :=
  _ ← ocap_code candidate ;; tcr_check_code candidate.

Definition ocap_res (candidate : nat * dspr.node) (h : heap) :
    option ((nat * bool) * heap) :=
  if get_heap h open_pre.done_loc then None
  else if get_heap h open_pre.initialized_loc then
    if get_heap h open_pre.revealed_loc then
      match get_heap h (open_pre.pp_loc T) with
      | Some _ =>
          if candidate.1 \in get_heap h open_pre.opened_loc then None
          else
            Some (match open_pre.target_at T ts
                          (get_heap h open_pre.targets_loc) candidate.1 with
                  | None => (candidate.1, true)
                  | Some (_, x) => (candidate.1, x != candidate.2)
                  end,
                  set_heap h open_pre.done_loc true)
      | None => None
      end
    else None
  else None.

Lemma ocap_pr candidate h :
  Pr_code (ocap_code candidate) h = odist (ocap_res candidate h).
Proof.
rewrite /ocap_code /ocap_res Pr_code_get.
case: (get_heap h open_pre.done_loc) => /=.
- by rewrite Pr_code_fail.
- rewrite Pr_code_get.
  case: (get_heap h open_pre.initialized_loc) => /=; last by rewrite Pr_code_fail.
  rewrite Pr_code_get.
  case: (get_heap h open_pre.revealed_loc) => /=; last by rewrite Pr_code_fail.
  rewrite Pr_code_get.
  case: (get_heap h (open_pre.pp_loc T)) => [pp|] /=; last by rewrite Pr_code_fail.
  rewrite !Pr_code_get.
  case: (candidate.1 \in get_heap h open_pre.opened_loc) => /=;
    first by rewrite Pr_code_fail.
  rewrite Pr_code_put.
  by case: (open_pre.target_at T ts _ _) => [[t x]|] /=; rewrite Pr_code_ret.
Qed.

Definition tev2 (candidate : nat * dspr.node) (h : heap) : bool :=
  match ocap_res candidate h with
  | None => false
  | Some (_, h') =>
      get_heap h' smtcr.tcr_rev_loc &&
      match getm (get_heap h' (smtcr.tcr_tgts_loc T)) candidate.1 with
      | Some (t0, m0) =>
          match get_heap h' (smtcr.tcr_pp_loc T) with
          | Some pp => (encode candidate.2 != m0) &&
              (th_eval T pp t0 (encode candidate.2) == th_eval T pp t0 m0)
          | None => false
          end
      | None => false
      end
  end.

Lemma tcr_term_ge candidate h :
  ((tev2 candidate h)%:R : R) <= dfst (Pr_code (tcr_term candidate) h) true.
Proof.
rewrite /tcr_term Pr_code_bind ocap_pr /tev2.
case: (ocap_res candidate h) => [[[u c] h']|] /=; last first.
- by rewrite /odist /=; exact: ge0_mu.
rewrite dfst_dlet_commut dlet_unit /= /tcr_check_code Pr_code_get /=.
case: (get_heap h' tcr_rev_loc) => /=; last by exact: ge0_mu.
rewrite Pr_code_get /=.
case: (get_heap h' (tcr_tgts_loc T) candidate.1) => [[t0 m0]|] /=;
  last by exact: ge0_mu.
rewrite Pr_code_get /=.
case: (get_heap h' (tcr_pp_loc T)) => [pp|] /=; last by exact: ge0_mu.
rewrite Pr_code_ret.
case: ((encode candidate.2 != m0) && _) => /=.
- by rewrite (dmargin_dunit (true, h') fst) dunit1E /=; exact: lexx.
- exact: ge0_mu.
Qed.

End TcrRun.
