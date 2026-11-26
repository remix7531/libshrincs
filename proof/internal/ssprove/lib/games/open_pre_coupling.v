(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_coupling

    Oracle couplings for the static OpenPRE candidate simulator. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr games.open_pre
  toolkit.relational_rules chain.ud.
From Shrincs Require Import games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma open_pre_dspr_batch_frame (T : thf) txs h0 h1 :
  heap_ignore (open_pre_dspr_private T) (h0, h1) ->
  heap_ignore (open_pre_dspr_private T) (h0, dspr_commit_batch T txs h1).
Proof.
elim: txs h1 => [|tx txs ih] h1 h; first exact: h.
change (heap_ignore (open_pre_dspr_private T)
  (h0, dspr_commit_batch T txs (dspr_commit T tx h1))).
apply: ih.
rewrite /dspr_commit.
eapply heap_ignore_set_r.
- by rewrite /open_pre_dspr_private !domm_set !in_fsetU !in_fset1 !eqxx !orbT.
- eapply heap_ignore_set_r.
  + by rewrite /open_pre_dspr_private !domm_set !in_fsetU !in_fset1 !eqxx !orbT.
  + exact: h.
Qed.

Lemma open_pre_dspr_inv_uninitialized (T : thf) ts h0 h1 :
  open_pre_dspr_inv T ts (h0, h1) ->
  get_heap h0 open_pre.initialized_loc = false ->
  [/\ get_heap h1 (dspr.tweaks_loc T) = [::],
      get_heap h1 (dspr.targets_loc T) = emptym,
      get_heap h0 open_pre.revealed_loc = false,
      get_heap h1 dspr.revealed_loc = false &
      get_heap h1 dspr.done_loc = false].
Proof.
move=> [[[[[[[[[[hh hp] ht] hw] hr] hd] hi] hlocal] hdone] hsize] hrevi] hin.
change (get_heap h1 (dspr.tweaks_loc T) =
  if get_heap h0 open_pre.initialized_loc then ts else [::]) in hw.
change (get_heap h0 open_pre.revealed_loc ->
  get_heap h0 open_pre.initialized_loc) in hrevi.
change (get_heap h0 open_pre.revealed_loc =
  get_heap h1 dspr.revealed_loc) in hr.
change (false = get_heap h1 dspr.done_loc) in hd.
change (size (get_heap h0 open_pre.targets_loc) =
  if get_heap h0 open_pre.initialized_loc then size ts else 0%nat) in hsize.
rewrite hin in hw hsize hrevi.
have hrev : get_heap h0 open_pre.revealed_loc = false.
{ apply/negbTE/negP => hv.
  by move: (hrevi hv). }
have hnil : get_heap h0 open_pre.targets_loc = [::].
{ exact: size0nil hsize. }
change (forall j, getm (get_heap h1 (dspr.targets_loc T)) j =
  open_pre.target_at T ts (get_heap h0 open_pre.targets_loc) j) in ht.
rewrite hnil in ht.
have htargets : get_heap h1 (dspr.targets_loc T) = emptym.
{ apply/eq_fmap => j.
  rewrite ht /open_pre.target_at.
  by destruct ts; rewrite /= nth_nil. }
by split; rewrite ?hw ?htargets ?hrev -?hr -?hd.
Qed.

Lemma open_pre_dspr_batch_get (T : thf) txs h (l : Location) :
  l.1 != (dspr.targets_loc T).1 -> l.1 != (dspr.tweaks_loc T).1 ->
  get_heap (dspr_commit_batch T txs h) l = get_heap h l.
Proof.
move=> ht hw.
elim: txs h => [|tx txs ih] h; first reflexivity.
change (get_heap (dspr_commit_batch T txs (dspr_commit T tx h)) l =
  get_heap h l).
by rewrite ih /dspr_commit !get_set_heap_neq.
Qed.

Lemma open_pre_dspr_inv_commit (T : thf) ts xs h0 h1 :
  open_pre_dspr_inv T ts (h0, h1) ->
  get_heap h0 open_pre.initialized_loc = false ->
  isSome (get_heap h0 (open_pre.pp_loc T)) -> size xs = size ts ->
  open_pre_dspr_inv T ts
    (set_heap (set_heap h0 open_pre.targets_loc xs)
       open_pre.initialized_loc true,
     set_heap (set_heap (dspr_commit_batch T (zip ts xs) h1)
       open_pre.targets_loc xs) open_pre.initialized_loc true).
Proof.
move=> hpre hin hpp hxs.
have [hw ht hrev0 hrev1 hd] :=
  open_pre_dspr_inv_uninitialized T ts h0 h1 hpre hin.
have hpre' := hpre.
case: hpre' =>
  [[[[[[[[[[hh hp] htargets] htws] hr] hdone] hi] hlocal] hd0] hsize] hrevi].
have hframe := open_pre_dspr_batch_frame T (zip ts xs) h0 h1 hh.
have hf := put_pre_cond_heap_ignore open_pre.targets_loc xs
  (open_pre_dspr_private T) _ _ hframe.
have hf' := put_pre_cond_heap_ignore open_pre.initialized_loc true
  (open_pre_dspr_private T) _ _ hf.
rewrite /open_pre_dspr_inv.
repeat split.
all: try exact: hf'.
all: rewrite /rel_app /get_side /=.
all: get_heap_simpl.
all: try (rewrite open_pre_dspr_batch_get //).
all: try exact: hp.
all: try exact: hr.
all: try exact: hdone.
all: try exact: hd0.
all: try exact: hxs.
all: try by [].
- rewrite !get_set_heap_neq //.
  rewrite open_pre_dspr_batch_get //.
- move=> j.
  rewrite (get_set_heap_neq _ open_pre.initialized_loc _
    (dspr.targets_loc T)) //.
  rewrite (get_set_heap_neq _ open_pre.targets_loc _ (dspr.targets_loc T)) //.
  rewrite (get_set_heap_neq _ open_pre.initialized_loc _
    open_pre.targets_loc) //.
  rewrite get_set_heap_eq /open_pre.target_at.
  exact: dspr_commit_batch_empty T (zip ts xs) h1 j hw ht.
- rewrite !get_set_heap_neq // dspr_commit_batch_tweaks hw /=.
  by apply: unzip1_zip; rewrite hxs.
- by rewrite !get_set_heap_neq // open_pre_dspr_batch_get //.
- by rewrite !get_set_heap_neq // open_pre_dspr_batch_get //.
- by rewrite !get_set_heap_neq //.
- by rewrite !get_set_heap_neq // !open_pre_dspr_batch_get //.
- by rewrite !get_set_heap_neq //.
- rewrite (get_set_heap_neq _ open_pre.initialized_loc _
    open_pre.targets_loc) //.
  by rewrite get_set_heap_eq hxs.
Qed.

Lemma open_pre_dspr_inv_seed (T : thf) ts h0 h1 pp :
  open_pre_dspr_inv T ts (h0, h1) ->
  get_heap h0 open_pre.initialized_loc = false ->
  open_pre_dspr_inv T ts
    (set_heap h0 (open_pre.pp_loc T) (Some pp),
     set_heap h1 (dspr.pp_loc T) (Some pp)).
Proof.
move=> hpre hin.
have [hw ht hrev0 hrev1 hd] :=
  open_pre_dspr_inv_uninitialized T ts h0 h1 hpre hin.
case: hpre =>
  [[[[[[[[[[hh hp] htargets] htws] hr] hdone] hi] hlocal] hd0] hsize] hrevi].
have hrev : get_heap h1 open_pre.revealed_loc = false.
{ rewrite -(hh open_pre.revealed_loc) //.
  by rewrite /open_pre_dspr_private; fmap_solve. }
have hf : heap_ignore (open_pre_dspr_private T)
  (set_heap h0 (open_pre.pp_loc T) (Some pp),
   set_heap h1 (dspr.pp_loc T) (Some pp)).
{ eapply heap_ignore_set_l.
  - by rewrite /open_pre_dspr_private !domm_set !in_fsetU !in_fset1 eqxx.
  - eapply heap_ignore_set_r.
    + by rewrite /open_pre_dspr_private !domm_set !in_fsetU !in_fset1
        !eqxx ?orbT.
    + exact: hh. }
rewrite /open_pre_dspr_inv.
repeat split.
all: try exact: hf.
all: rewrite /rel_app /get_side /=.
all: rewrite ?get_set_heap_eq.
all: try by rewrite !get_set_heap_neq //.
- reflexivity.
- by rewrite !get_set_heap_neq // hrev.
Qed.
