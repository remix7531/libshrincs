(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_events

    Terminal checks of the OpenPRE run as events about the adversary view
    and the hidden preimage of the candidate slot. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_terminal games.defer games.open_pre_defer
  games.open_pre_average games.open_pre_resampling.
From Shrincs Require Import games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Events.
Context (T : thf) (encode : dspr.node -> th_M T) (ts : seq (th_T T)).

(** The shape shared by every terminal check of the OpenPRE protocol. *)
Definition chk_code (rf : th_PP T -> th_T T -> dspr.node -> dspr.node -> bool)
    (candidate : nat * dspr.node) : raw_code 'bool :=
  done ← get open_pre.done_loc ;; #assert ~~ done ;;
  initialized ← get open_pre.initialized_loc ;; #assert initialized ;;
  revealed ← get open_pre.revealed_loc ;; #assert revealed ;;
  pp ← getSome (open_pre.pp_loc T) ;;
  xs ← get open_pre.targets_loc ;;
  opened ← get open_pre.opened_loc ;;
  #assert candidate.1 \notin opened ;;
  #put open_pre.done_loc := true ;;
  match open_pre.target_at T ts xs candidate.1 with
  | None => ret false
  | Some (t, x) => ret (rf pp t x candidate.2)
  end.

Definition chk_res (rf : th_PP T -> th_T T -> dspr.node -> dspr.node -> bool)
    (candidate : nat * dspr.node) (h : heap) : option (bool * heap) :=
  if get_heap h open_pre.done_loc then None
  else if get_heap h open_pre.initialized_loc then
    if get_heap h open_pre.revealed_loc then
      match get_heap h (open_pre.pp_loc T) with
      | Some pp =>
          if candidate.1 \in get_heap h open_pre.opened_loc then None
          else
            Some (match open_pre.target_at T ts
                          (get_heap h open_pre.targets_loc) candidate.1 with
                  | None => false
                  | Some (t, x) => rf pp t x candidate.2
                  end,
                  set_heap h open_pre.done_loc true)
      | None => None
      end
    else None
  else None.

Lemma chk_pr rf candidate h :
  Pr_code (chk_code rf candidate) h = odist (chk_res rf candidate h).
Proof.
rewrite /chk_code /chk_res Pr_code_get.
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

Lemma dfst_odist_true (o : option (bool * heap)) :
  dfst (odist o) true = (match o with Some r => r.1 | None => false end)%:R.
Proof.
case: o => [[v h']|] /=.
- by rewrite (dmargin_dunit (v, h') fst true) dunit1E eqb_id.
- by rewrite /odist dmarginE dlet_null_ext dnullE.
Qed.

Lemma chk_event rf candidate h :
  dfst (Pr_code (chk_code rf candidate) h) true =
  (exo_event T encode ts
    (fun s x => rf s.1.1.1 s.1.1.2 x s.1.2) (candidate, h))%:R.
Proof.
rewrite chk_pr dfst_odist_true.
rewrite /exo_event /exo /chk_res /=.
case: (get_heap h open_pre.done_loc) => /=.
- by case: (get_heap h (open_pre.pp_loc T)) => [pp|] //;
    case: (open_pre.target_at T ts _ _) => [[t x]|].
- case: (get_heap h open_pre.initialized_loc) => /=;
    last by case: (get_heap h (open_pre.pp_loc T)) => [pp|] //;
      case: (open_pre.target_at T ts _ _) => [[t x]|].
  case: (get_heap h open_pre.revealed_loc) => /=;
    last by case: (get_heap h (open_pre.pp_loc T)) => [pp|] //;
      case: (open_pre.target_at T ts _ _) => [[t x]|].
  case: (get_heap h (open_pre.pp_loc T)) => [pp|] //.
  case: (candidate.1 \in get_heap h open_pre.opened_loc) => /=;
    case: (open_pre.target_at T ts _ _) => [[t x]|] //.
Qed.

Definition psi_succ (s : view T) : bool :=
  (~~ false) && (vfun T encode s s.1.2 == s.2).

Definition psi_dec (bit : bool) (s : view T) (x : dspr.node) : bool :=
  if bit then dspr.second_preimage (vfun T encode s) x ==
      fiber_guess dspr.finite_node x s.1.2 false
  else dspr.second_preimage (vfun T encode s) x.

Definition psi_col (s : view T) (x : dspr.node) : bool :=
  (~~ false) && (x != s.1.2) && (vfun T encode s s.1.2 == s.2).

End Events.

Section Core.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)) (b : bool)
  (LA : Locations) (hsep : fseparate LA (open_pre.locations T))
  (c : raw_code ('nat × dspr.node))
  (vc : valid_code LA (open_pre.I_prefix T) c).

Let mu := runmu T encode target_class p ts b c.

Lemma open_pre_core :
  \P_[mu] (exo_event T encode ts (fun s _ => psi_succ T encode s)) <=
    Num.max 0
      (\P_[mu] (exo_event T encode ts (psi_dec T encode true)) -
       \P_[mu] (exo_event T encode ts (psi_dec T encode false))) +
    3 * \P_[mu] (exo_event T encode ts (psi_col T encode)).
Proof.
rewrite (pr_exo_marg T encode target_class p ts b c (psi_succ T encode)).
rewrite (pr_exo T encode target_class p ts b LA hsep c vc (psi_dec T encode true)).
rewrite (pr_exo T encode target_class p ts b LA hsep c vc (psi_dec T encode false)).
rewrite (pr_exo T encode target_class p ts b LA hsep c vc (psi_col T encode)).
exact: (open_pre_countable_family dspr.finite_node (th_N T) (view T)
  (dmargin fst (vnu T encode target_class p ts b c))
  (fun s => vfun T encode s) (fun s => s.2) (fun s => s.1.2) (fun _ => false)).
Qed.

End Core.
