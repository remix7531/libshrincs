(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.sampling.tcr_service

    Known-answer lemmas for the static target-collision game at the
    stateless hash [shrincs_thf]. The target class [cls] and the budget [p]
    are parameters, so every stateless TCR reduction (WOTS-TW chains, type-1
    compressions, trees, FORS leaves and roots) shares them. Queries outside
    the class use EVAL, in-class queries commit a target, and the public seed
    is the game's lazily sampled one. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From mathcomp Require Import word_ssrZ word.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition tcr_msg : choice_type := 'list ('word U8).

Definition tcr_eval_op : opsig := (EVAL, (tweak × tcr_msg, bytes 16)).
Definition tcr_query_op : opsig := (smtcr.TQUERY, (tweak × tcr_msg, bytes 16)).
Definition tcr_check_op : opsig := (smtcr.CHECK, ('nat × tcr_msg, 'bool)).
Definition tcr_reveal_op : opsig := (smtcr.GETPP, ('unit, bytes 16)).

Definition tcr_pp_loc := smtcr.tcr_pp_loc shrincs_thf.
Definition tcr_tgts_loc := smtcr.tcr_tgts_loc shrincs_thf.
Definition tcr_tws_loc := smtcr.tcr_tws_loc shrincs_thf.
Definition tcr_rev_loc := smtcr.tcr_rev_loc.

Section Service.
Context (cls : tweak -> bool) (p : nat) (bit : bool).

Local Abbreviation G := (smtcr.SMTCR_game shrincs_thf cls p bit).

Lemma tcr_eval_known (T : choiceType) pp t m (k : bytes 16 -> raw_code T) h :
  ~~ cls t ->
  get_heap h tcr_pp_loc = Some pp ->
  Pr_code (bind (resolve G tcr_eval_op (t, m)) k) h =
  Pr_code (k (Th pp t m)) h.
Proof.
move=> ht hp.
rewrite /tcr_eval_op /smtcr.SMTCR_game /resolve /= coerce_kleisliE.
by rewrite ht /= Pr_code_get hp.
Qed.

Lemma tcr_query_known (T : choiceType) pp t m (k : bytes 16 -> raw_code T) h :
  cls t ->
  get_heap h tcr_pp_loc = Some pp ->
  get_heap h tcr_rev_loc = false ->
  size (get_heap h tcr_tws_loc) < p ->
  t \notin get_heap h tcr_tws_loc ->
  Pr_code (bind (resolve G tcr_query_op (t, m)) k) h =
  Pr_code (k (Th pp t m))
    (set_heap
      (set_heap h tcr_tgts_loc
        (setm (get_heap h tcr_tgts_loc) (size (get_heap h tcr_tws_loc)) (t, m)))
      tcr_tws_loc (rcons (get_heap h tcr_tws_loc) t)).
Proof.
move=> hc hp hr hb hf.
rewrite /tcr_query_op /smtcr.SMTCR_game /resolve /= coerce_kleisliE.
rewrite hc /= Pr_code_get hr /= Pr_code_get hb /= hf /= Pr_code_get.
rewrite !Pr_code_put Pr_code_get !get_set_heap_neq // hp.
reflexivity.
Qed.

Lemma tcr_check_known (T : choiceType) pp j t m0 m (k : bool -> raw_code T) h :
  get_heap h tcr_pp_loc = Some pp ->
  get_heap h tcr_rev_loc = true ->
  getm (get_heap h tcr_tgts_loc) j = Some (t, m0) ->
  Pr_code (bind (resolve G tcr_check_op (j, m)) k) h =
  Pr_code (k (bit && ((m != m0) && (Th pp t m == Th pp t m0)))) h.
Proof.
move=> hp hr ht.
rewrite /tcr_check_op /smtcr.SMTCR_game /resolve /= coerce_kleisliE.
rewrite Pr_code_get hr /=.
case: bit => /=; last reflexivity.
by rewrite Pr_code_get ht Pr_code_get hp.
Qed.

Lemma tcr_reveal_known (T : choiceType) pp (k : bytes 16 -> raw_code T) h :
  get_heap h tcr_pp_loc = Some pp ->
  Pr_code (bind (resolve G tcr_reveal_op tt) k) h =
  Pr_code (k pp) (set_heap h tcr_rev_loc true).
Proof.
move=> hp.
rewrite /tcr_reveal_op /smtcr.SMTCR_game /resolve /= coerce_kleisliE.
by rewrite Pr_code_get hp /= Pr_code_put.
Qed.

(** An outside-class EVAL pins the lazily sampled public seed. *)
Lemma tcr_eval_lazy t m :
  ~~ cls t ->
  resolve G tcr_eval_op (t, m) =
  (po ← get tcr_pp_loc ;;
   pp ← (match po with
         | Some pp => ret pp
         | None => pp ← dBytes 16 ;; #put tcr_pp_loc := Some pp ;; ret pp
         end) ;;
   ret (Th pp t m)).
Proof.
move=> ht.
rewrite /tcr_eval_op /smtcr.SMTCR_game /resolve /= coerce_kleisliE.
by rewrite ht.
Qed.

End Service.

(* ------------------------------------------------------------------ *)
(** ** Committed-target bookkeeping *)

Definition tcr_commit_step (h : heap) (target : tweak * tcr_msg) : heap :=
  set_heap
    (set_heap h tcr_tgts_loc
      (setm (get_heap h tcr_tgts_loc) (size (get_heap h tcr_tws_loc)) target))
    tcr_tws_loc (rcons (get_heap h tcr_tws_loc) target.1).

Definition tcr_commit_heap (h : heap) (targets : seq (tweak * tcr_msg)) : heap :=
  foldl tcr_commit_step h targets.

Lemma tcr_commit_heap_cat h xs ys :
  tcr_commit_heap h (xs ++ ys) = tcr_commit_heap (tcr_commit_heap h xs) ys.
Proof. exact: foldl_cat. Qed.

Lemma tcr_commit_heap_seed h targets :
  get_heap (tcr_commit_heap h targets) tcr_pp_loc = get_heap h tcr_pp_loc.
Proof.
elim: targets h => [|target targets ih] h //=.
by rewrite /tcr_commit_heap /= -/tcr_commit_heap ih /tcr_commit_step
  !get_set_heap_neq.
Qed.

Lemma tcr_commit_heap_revealed h targets :
  get_heap (tcr_commit_heap h targets) tcr_rev_loc = get_heap h tcr_rev_loc.
Proof.
elim: targets h => [|target targets ih] h //=.
by rewrite /tcr_commit_heap /= -/tcr_commit_heap ih /tcr_commit_step
  !get_set_heap_neq.
Qed.

Lemma tcr_commit_heap_tweaks h targets :
  get_heap (tcr_commit_heap h targets) tcr_tws_loc =
  get_heap h tcr_tws_loc ++ unzip1 targets.
Proof.
elim: targets h => [|target targets ih] h; first by rewrite cats0.
by rewrite /tcr_commit_heap /= -/tcr_commit_heap ih /tcr_commit_step
  get_set_heap_eq -cat_rcons.
Qed.

Lemma tcr_commit_heap_table h targets :
  get_heap h tcr_tws_loc = [::] ->
  get_heap h tcr_tgts_loc = emptym ->
  get_heap (tcr_commit_heap h targets) tcr_tgts_loc = qmap_from 0 targets.
Proof.
move=> ht hg.
elim/last_ind: targets => [|targets t ih]; first exact: hg.
rewrite -cats1 tcr_commit_heap_cat /tcr_commit_heap /= /tcr_commit_step.
rewrite get_set_heap_neq // get_set_heap_eq.
change (setm (get_heap (tcr_commit_heap h targets) tcr_tgts_loc)
  (size (get_heap (tcr_commit_heap h targets) tcr_tws_loc)) t =
  qmap_from 0 (targets ++ [:: t])).
by rewrite ih tcr_commit_heap_tweaks ht cat0s /unzip1 size_map cats1
  qmap_from_rcons add0n.
Qed.

Lemma tcr_commit_heap_lookup h targets target :
  get_heap h tcr_tws_loc = [::] ->
  get_heap h tcr_tgts_loc = emptym ->
  target \in targets ->
  getm (get_heap (tcr_commit_heap h targets) tcr_tgts_loc) (index target targets) =
  Some target.
Proof.
move=> ht hg hin.
rewrite (tcr_commit_heap_table h targets ht hg)
  -[index target targets]add0n qmap_from_get.
have hi : index target targets < size targets by rewrite index_mem.
have [x hx] := qnth_some targets (index target targets) hi.
have he := qnth_nth target targets (index target targets) x hx.
rewrite nth_index // in he.
by rewrite -he in hx.
Qed.

(** A committed prefix and suffix keep their freshness and budget. *)
Lemma tcr_commit_prefix_fresh h (xs ys : seq (tweak * tcr_msg)) :
  uniq (get_heap h tcr_tws_loc ++ unzip1 (xs ++ ys)) ->
  uniq (get_heap h tcr_tws_loc ++ unzip1 xs).
Proof. by rewrite /unzip1 map_cat catA cat_uniq => /and3P[]. Qed.

Lemma tcr_commit_suffix_fresh h xs ys :
  uniq (get_heap h tcr_tws_loc ++ unzip1 (xs ++ ys)) ->
  uniq (get_heap (tcr_commit_heap h xs) tcr_tws_loc ++ unzip1 ys).
Proof. by rewrite tcr_commit_heap_tweaks /unzip1 map_cat catA. Qed.

Lemma tcr_commit_prefix_budget p h (xs ys : seq (tweak * tcr_msg)) :
  size (get_heap h tcr_tws_loc) + size (xs ++ ys) <= p ->
  size (get_heap h tcr_tws_loc) + size xs <= p.
Proof.
rewrite size_cat addnA => hb.
exact: leq_trans (leq_addr _ _) hb.
Qed.

Lemma tcr_commit_suffix_budget p h xs ys :
  size (get_heap h tcr_tws_loc) + size (xs ++ ys) <= p ->
  size (get_heap (tcr_commit_heap h xs) tcr_tws_loc) + size ys <= p.
Proof.
by rewrite tcr_commit_heap_tweaks !size_cat /unzip1 size_map addnA.
Qed.
