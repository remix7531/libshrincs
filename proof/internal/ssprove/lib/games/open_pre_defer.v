(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_defer

    Deferred decision for the adaptive OpenPRE game. Rotating the hidden
    preimage of one slot inside its fibre preserves the run distribution
    restricted to the runs that never open that slot. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.defer games.fiber_perm games.uniform_seq toolkit.sample_seq.
From Shrincs Require Import games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Twist.
Context (T : thf) (encode : dspr.node -> th_M T) (ts : seq (th_T T)) (j : nat).

Definition slot_fun pp t : dspr.finite_node -> th_N T :=
  fun z => th_eval T pp t (encode z).

Definition twist (h : heap) : heap :=
  match get_heap h (open_pre.pp_loc T),
        open_pre.target_at T ts (get_heap h open_pre.targets_loc) j with
  | Some pp, Some (t, x) =>
      set_heap h open_pre.targets_loc
        (set_nth x (get_heap h open_pre.targets_loc) j
          (fiber_next dspr.finite_node (th_N T) (slot_fun pp t) x))
  | _, _ => h
  end.

Definition slot_bad (h : heap) : bool :=
  j \in get_heap h open_pre.opened_loc.

Definition slot_inv (h : heap) : Prop :=
  (get_heap h open_pre.initialized_loc = false ->
    get_heap h open_pre.targets_loc = [::]) /\
  (get_heap h open_pre.initialized_loc = true ->
    isSome (get_heap h (open_pre.pp_loc T)) /\
    size (get_heap h open_pre.targets_loc) = size ts).

Lemma twist_bad h : slot_bad (twist h) = slot_bad h.
Proof.
rewrite /twist /slot_bad.
case: (get_heap h (open_pre.pp_loc T)) => [pp|] //.
case: (open_pre.target_at T ts _ j) => [[t x]|] //.
by rewrite get_set_heap_neq.
Qed.

Lemma twist_empty h : get_heap h open_pre.targets_loc = [::] -> twist h = h.
Proof.
move=> he; rewrite /twist he.
case: (get_heap h (open_pre.pp_loc T)) => [pp|] //.
by rewrite /open_pre.target_at; case: ts => [|t ts'] /=; rewrite nth_nil.
Qed.

Lemma twist_get_other (l : Location) h :
  l.1 != open_pre.targets_loc.1 -> get_heap (twist h) l = get_heap h l.
Proof.
move=> hl; rewrite /twist.
case: (get_heap h (open_pre.pp_loc T)) => [pp|] //.
case: (open_pre.target_at T ts _ j) => [[t x]|] //.
by rewrite get_set_heap_neq.
Qed.

Lemma twist_set_other (l : Location) v h :
  (open_pre.pp_loc T).1 != l.1 -> open_pre.targets_loc.1 != l.1 ->
  twist (set_heap h l v) = set_heap (twist h) l v.
Proof.
move=> hp ht; rewrite /twist !get_set_heap_neq //.
case: (get_heap h (open_pre.pp_loc T)) => [pp|] //.
case: (open_pre.target_at T ts _ j) => [[t x]|] //.
by rewrite set_heap_commut // eq_sym.
Qed.

Lemma target_at_nil i : open_pre.target_at T ts [::] i = None.
Proof.
by rewrite /open_pre.target_at; case: ts => [|t ts'] /=; rewrite nth_nil.
Qed.

Lemma target_at_set_nth (x0 x' : dspr.node) :
  forall (ts' : seq (th_T T)) (xs : seq dspr.node) i i',
  size ts' = size xs -> i != i' -> (i < size xs)%nat ->
  open_pre.target_at T ts' (set_nth x0 xs i x') i' =
  open_pre.target_at T ts' xs i'.
Proof.
elim=> [|t ts' ih] [|x xs] // i i' hs hne hi.
- case: hs => hs.
  case: i hne hi => [|i] hne hi.
  + case: i' hne => [|i'] hne.
    * by rewrite eqxx in hne.
    * by rewrite /open_pre.target_at.
  + case: i' hne => [|i'] hne.
    * by rewrite /open_pre.target_at.
    * have := ih xs i i' hs hne hi.
      by rewrite /open_pre.target_at /=.
Qed.

Lemma target_at_twist h i :
  slot_inv h -> i != j ->
  open_pre.target_at T ts (get_heap (twist h) open_pre.targets_loc) i =
  open_pre.target_at T ts (get_heap h open_pre.targets_loc) i.
Proof.
move=> [hi0 hi1] hne; rewrite /twist.
case: (get_heap h (open_pre.pp_loc T)) => [pp|] //.
case hat: (open_pre.target_at T ts (get_heap h open_pre.targets_loc) j)
  => [[t x]|] //.
rewrite get_set_heap_eq.
case hin: (get_heap h open_pre.initialized_loc).
- have [_ hs] := hi1 hin.
  have hlt : (j < size (get_heap h open_pre.targets_loc))%nat.
  { apply: contraT => hge.
    have hle : (size (get_heap h open_pre.targets_loc) <= j)%nat
      by rewrite leqNgt.
    have hn : open_pre.target_at T ts (get_heap h open_pre.targets_loc) j = None.
    { rewrite /open_pre.target_at nth_default //.
      rewrite size_map size_zip.
      exact: leq_trans (geq_minr _ _) hle. }
    have h' : Some (t, x) = None := etrans (esym hat) hn.
    by discriminate h'. }
  have hne' : j != i by rewrite eq_sym.
  exact: (target_at_set_nth _ _ ts _ j i (esym hs) hne' hlt).
- by rewrite (hi0 hin) target_at_nil in hat.
Qed.

Definition odist {U : choiceType} (o : option (U * heap)) :
    {distr (U * heap) / R} :=
  match o with Some q => dunit q | None => dnull end.

(** A deterministic oracle whose result commutes with the twist. *)
Lemma det_equi (U : choiceType) (res : heap -> option (U * heap)) h :
  res (twist h) = omap (tw_pair twist) (res h) ->
  ndist (bad_pair slot_bad) (odist (res (twist h))) =
  dmargin (tw_pair twist) (ndist (bad_pair slot_bad) (odist (res h))).
Proof.
move=> he; rewrite he.
case: (res h) => [q|] /=.
- rewrite /ndist !dlet_unit_ext /bad_pair /tw_pair /= twist_bad.
  case: (slot_bad q.2).
  + by rewrite dmarginE dlet_null_ext.
  + by rewrite dmarginE dlet_unit_ext.
- by rewrite ndist_null dmarginE dlet_null_ext.
Qed.

End Twist.

Section Oracles.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)) (j : nat)
  (b : bool).

Local Abbreviation G := (open_pre.G_open_pre T encode target_class p ts b).
Local Abbreviation twist := (twist T encode ts j).
Local Abbreviation slot_bad := (slot_bad j).

Lemma Pr_code_fail (A : choice_type) (h : heap) :
  Pr_code (@fail A) h = dnull.
Proof. by rewrite /fail Pr_code_sample dlet_null_ext. Qed.

Definition reveal_res (h : heap) : option (th_PP T * heap) :=
  if get_heap h open_pre.done_loc then None
  else if get_heap h open_pre.initialized_loc then
    match get_heap h (open_pre.pp_loc T) with
    | Some pp => Some (pp, set_heap h open_pre.revealed_loc true)
    | None => None
    end
  else None.

Lemma reveal_pr h :
  Pr_code (resolve G (mkopsig open_pre.OREVEAL 'unit (th_PP T)) tt) h =
  odist (reveal_res h).
Proof.
have he : resolve G (mkopsig open_pre.OREVEAL 'unit (th_PP T)) tt =
  (done ← get open_pre.done_loc ;; #assert ~~ done ;;
   initialized ← get open_pre.initialized_loc ;; #assert initialized ;;
   pp ← getSome (open_pre.pp_loc T) ;;
   #put open_pre.revealed_loc := true ;;
   ret pp) by simplify_linking.
rewrite he /reveal_res Pr_code_get.
case: (get_heap h open_pre.done_loc) => /=.
- by rewrite Pr_code_fail.
- rewrite Pr_code_get.
  case: (get_heap h open_pre.initialized_loc) => /=.
  + rewrite Pr_code_get.
    case: (get_heap h (open_pre.pp_loc T)) => [pp|] /=.
    * by rewrite Pr_code_put Pr_code_ret.
    * by rewrite Pr_code_fail.
  + by rewrite Pr_code_fail.
Qed.

Lemma reveal_equi h :
  reveal_res (twist h) = omap (tw_pair twist) (reveal_res h).
Proof.
rewrite /reveal_res.
rewrite !(twist_get_other T encode ts j _ h) //.
case: (get_heap h open_pre.done_loc) => //.
case: (get_heap h open_pre.initialized_loc) => //.
case: (get_heap h (open_pre.pp_loc T)) => [pp|] //=.
by rewrite /tw_pair /= (twist_set_other T encode ts j) //.
Qed.

Definition open_res (j' : nat) (h : heap) : option (dspr.node * heap) :=
  if get_heap h open_pre.done_loc then None
  else if get_heap h open_pre.initialized_loc then
    if get_heap h open_pre.revealed_loc then
      match open_pre.target_at T ts (get_heap h open_pre.targets_loc) j' with
      | Some (_, x) =>
          Some (x, set_heap h open_pre.opened_loc
            (rcons (get_heap h open_pre.opened_loc) j'))
      | None => None
      end
    else None
  else None.

Lemma open_pr j' h :
  Pr_code (resolve G (mkopsig open_pre.OOPEN 'nat dspr.node) j') h =
  odist (open_res j' h).
Proof.
have he : resolve G (mkopsig open_pre.OOPEN 'nat dspr.node) j' =
  (done ← get open_pre.done_loc ;; #assert ~~ done ;;
   initialized ← get open_pre.initialized_loc ;; #assert initialized ;;
   revealed ← get open_pre.revealed_loc ;; #assert revealed ;;
   xs ← get open_pre.targets_loc ;;
   match open_pre.target_at T ts xs j' with
   | None => fail
   | Some (_, x) =>
       opened ← get open_pre.opened_loc ;;
       #put open_pre.opened_loc := rcons opened j' ;;
       ret x
   end) by simplify_linking.
rewrite he /open_res Pr_code_get.
case: (get_heap h open_pre.done_loc) => /=.
- by rewrite Pr_code_fail.
- rewrite Pr_code_get.
  case: (get_heap h open_pre.initialized_loc) => /=; last by rewrite Pr_code_fail.
  rewrite Pr_code_get.
  case: (get_heap h open_pre.revealed_loc) => /=; last by rewrite Pr_code_fail.
  rewrite Pr_code_get.
  case: (open_pre.target_at T ts _ j') => [[t x]|] /=.
  + by rewrite Pr_code_get Pr_code_put Pr_code_ret.
  + by rewrite Pr_code_fail.
Qed.

Lemma open_self_bad h :
  ndist (bad_pair slot_bad) (odist (open_res j h)) = dnull.
Proof.
rewrite /open_res.
case: (get_heap h open_pre.done_loc); first by rewrite /= ndist_null.
case: (get_heap h open_pre.initialized_loc); last by rewrite /= ndist_null.
case: (get_heap h open_pre.revealed_loc); last by rewrite /= ndist_null.
case: (open_pre.target_at T ts _ j) => [[t x]|]; last by rewrite /= ndist_null.
rewrite /= /ndist dlet_unit_ext /bad_pair /slot_bad /=.
by rewrite get_set_heap_eq mem_rcons inE eqxx.
Qed.

Lemma open_equi j' h :
  slot_inv T ts h ->
  ndist (bad_pair slot_bad) (odist (open_res j' (twist h))) =
  dmargin (tw_pair twist) (ndist (bad_pair slot_bad) (odist (open_res j' h))).
Proof.
move=> hinv.
case hj: (j' == j).
- move/eqP: hj => ->.
  by rewrite !open_self_bad dmarginE dlet_null_ext.
- apply: det_equi.
  rewrite /open_res.
  rewrite (twist_get_other T encode ts j open_pre.done_loc h) //.
  rewrite (twist_get_other T encode ts j open_pre.initialized_loc h) //.
  rewrite (twist_get_other T encode ts j open_pre.revealed_loc h) //.
  rewrite (twist_get_other T encode ts j open_pre.opened_loc h) //.
  rewrite (target_at_twist T encode ts j h j' hinv (negbT hj)).
  case: (get_heap h open_pre.done_loc) => //.
  case: (get_heap h open_pre.initialized_loc) => //.
  case: (get_heap h open_pre.revealed_loc) => //.
  case: (open_pre.target_at T ts _ j') => [[t x]|] //=.
  by rewrite /tw_pair /= (twist_set_other T encode ts j) //.
Qed.

Lemma dmargin_id_in (A : choiceType) (f : A -> A) (mu : {distr A / R}) :
  (forall q, q \in dinsupp mu -> f q = q) -> dmargin f mu = mu.
Proof.
move=> hf.
rewrite dmarginE.
apply: distr_ext => z.
transitivity ((\dlet_(q <- mu) dunit q : {distr A / R}) z).
- apply: eq_in_dlet => // q hq z'.
  by rewrite (hf q hq).
- exact: dlet_dunit_id.
Qed.

Definition eval_res (t : th_T T) (m : th_M T) (pp : th_PP T) (h : heap) :
    option (th_N T * heap) :=
  if get_heap h open_pre.done_loc || target_class t then None
  else Some (th_eval T pp t m, h).

Lemma eval_pr t m h :
  Pr_code (resolve G (mkopsig EVAL (th_T T × th_M T) (th_N T)) (t, m)) h =
  match get_heap h (open_pre.pp_loc T) with
  | Some pp => odist (eval_res t m pp h)
  | None =>
      if get_heap h open_pre.done_loc || target_class t then dnull
      else \dlet_(pp <- Pr_fst (th_dPP T))
        dunit (th_eval T pp t m, set_heap h (open_pre.pp_loc T) (Some pp))
  end.
Proof.
have he : resolve G (mkopsig EVAL (th_T T × th_M T) (th_N T)) (t, m) =
  (done ← get open_pre.done_loc ;; #assert ~~ done ;;
   #assert ~~ target_class t ;;
   pp ← open_pre.get_pp T ;; ret (th_eval T pp t m)) by simplify_linking.
rewrite he Pr_code_get /eval_res.
case: (get_heap h open_pre.done_loc) => /=.
- by case: (get_heap h (open_pre.pp_loc T)) => [pp|] /=; rewrite Pr_code_fail.
- case: (target_class t) => /=.
  + by case: (get_heap h (open_pre.pp_loc T)) => [pp|] /=; rewrite Pr_code_fail.
  + rewrite /open_pre.get_pp Pr_code_get.
    case: (get_heap h (open_pre.pp_loc T)) => [pp|] /=.
    * by rewrite Pr_code_ret.
    * rewrite bind_assoc (Pr_code_fst (prog_valid (th_dPP T))).
      apply: eq_dlet => pp.
      by rewrite /= Pr_code_put Pr_code_ret.
Qed.

Lemma eval_equi t m h :
  slot_inv T ts h ->
  ndist (bad_pair slot_bad)
    (Pr_code (resolve G (mkopsig EVAL (th_T T × th_M T) (th_N T)) (t, m))
      (twist h)) =
  dmargin (tw_pair twist) (ndist (bad_pair slot_bad)
    (Pr_code (resolve G (mkopsig EVAL (th_T T × th_M T) (th_N T)) (t, m)) h)).
Proof.
move=> [hi0 hi1].
rewrite !eval_pr (twist_get_other T encode ts j (open_pre.pp_loc T) h) //.
rewrite (twist_get_other T encode ts j open_pre.done_loc h) //.
case hpp: (get_heap h (open_pre.pp_loc T)) => [pp|].
- apply: det_equi.
  rewrite /eval_res.
  rewrite (twist_get_other T encode ts j open_pre.done_loc h) //.
  by case: (orb (get_heap h open_pre.done_loc) (target_class t)).
- have hin : get_heap h open_pre.initialized_loc = false.
  { case hi: (get_heap h open_pre.initialized_loc) => //.
    by have [hs _] := hi1 hi; rewrite hpp in hs. }
  have het := hi0 hin.
  rewrite (twist_empty T encode ts j h het).
  case: (orb (get_heap h open_pre.done_loc) (target_class t)).
  + by rewrite ndist_null dmarginE dlet_null_ext.
  + symmetry; apply: dmargin_id_in => q hq.
    have [hq1 _] := dinsupp_ndist _ _ _ hq.
    move/dinsupp_dlet: hq1 => [pp' _ hq2].
    rewrite (in_dunit hq2) /tw_pair /=.
    rewrite (twist_empty T encode ts j) //.
    by rewrite get_set_heap_neq.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Initialization *)

Definition stw (pp : th_PP T) (ts' : seq (th_T T)) (j' : nat)
    (x : dspr.finite_node) : dspr.finite_node :=
  match drop j' ts' with
  | t :: _ => fiber_next dspr.finite_node (th_N T) (slot_fun T encode pp t) x
  | [::] => x
  end.

Definition slot_tw (pp : th_PP T) := stw pp ts j.

Lemma stw_inj pp ts' j' : injective (stw pp ts' j').
Proof.
rewrite /stw; case: (drop j' ts') => [|t _] //.
exact: fiber_next_inj.
Qed.

Definition qimg (ts' : seq (th_T T)) (pp : th_PP T) (xs : seq dspr.node) :=
  [seq th_eval T pp tx.1 (encode tx.2) | tx <- zip ts' xs].

Lemma qimg_rot pp :
  forall (ts' : seq (th_T T)) (xs : seq dspr.node) j',
  qimg ts' pp (rotseq (stw pp ts' j') j' xs) = qimg ts' pp xs.
Proof.
elim=> [|t ts' ih] [|x xs] j'.
1,2,3: by rewrite /qimg /=; case: j'.

case: j' => [|j'] /=.
- rewrite /qimg /stw /=; congr (_ :: _).
  have := fiber_next_image dspr.finite_node (th_N T) (slot_fun T encode pp t) x.
  by rewrite /slot_fun.
- rewrite /qimg /=; congr (_ :: _).
  exact: ih xs j'.
Qed.

Lemma rotseq_oversize (A : Type) (s : A -> A) j' (xs : seq A) :
  (size xs <= j')%nat -> rotseq s j' xs = xs.
Proof.
elim: xs j' => [|x xs ih] [|j'] hj //=.
by rewrite ih.
Qed.

Lemma rotseq_set_nth (A : Type) (x0 : A) (s : A -> A) j' (xs : seq A) :
  (j' < size xs)%nat ->
  rotseq s j' xs = set_nth x0 xs j' (s (nth x0 xs j')).
Proof.
elim: xs j' => [|x xs ih] [|j'] //= hj.
by rewrite ih.
Qed.

Lemma target_at_none_size :
  forall (ts' : seq (th_T T)) (xs : seq dspr.node) j',
  size ts' = size xs -> open_pre.target_at T ts' xs j' = None ->
  (size xs <= j')%nat.
Proof.
elim=> [|t ts' ih] [|x xs] j' // hs hat.
case: j' hat => [|j'] hat //.
case: hs => hs.
have := ih xs j' hs.
by rewrite /open_pre.target_at /= in hat *; exact.
Qed.

Lemma target_at_some :
  forall (ts' : seq (th_T T)) (xs : seq dspr.node) j' t x,
  size ts' = size xs -> open_pre.target_at T ts' xs j' = Some (t, x) ->
  (j' < size xs)%nat /\ (exists r, drop j' ts' = t :: r) /\
  forall x0, nth x0 xs j' = x.
Proof.
elim=> [|t0 ts' ih] [|x1 xs] j' t x hs hat.
- by move: hat; rewrite /open_pre.target_at /= nth_nil.
- by [].
- by [].
case: hs => hs.
case: j' hat => [|j'] hat.
- move: hat; rewrite /open_pre.target_at /= => [[e1 e2]].
  split; first by [].
  split; first by exists ts'; rewrite e1.
  by move=> x0; rewrite /= e2.
- have := ih xs j' t x hs.
  rewrite /open_pre.target_at /= in hat *.
  move=> /(_ hat) [h1 [h2 h3]].
  by split; [exact h1 | split; [exact h2 | exact h3]].
Qed.

Definition qpost (h0 : heap) (xs : seq dspr.node) : heap :=
  set_heap (set_heap h0 open_pre.targets_loc xs) open_pre.initialized_loc true.

Lemma twist_qpost h0 pp xs :
  get_heap h0 (open_pre.pp_loc T) = Some pp -> size xs = size ts ->
  twist (qpost h0 xs) = qpost h0 (rotseq (slot_tw pp) j xs).
Proof.
move=> hpp hs.
have hg1 : get_heap (qpost h0 xs) (open_pre.pp_loc T) = Some pp.
{ by rewrite /qpost !get_set_heap_neq. }
have hg2 : get_heap (qpost h0 xs) open_pre.targets_loc = xs.
{ by rewrite /qpost get_set_heap_neq // get_set_heap_eq. }
rewrite /twist hg1 hg2.
case hat: (open_pre.target_at T ts xs j) => [[t x]|].
- have [hlt [[r hr] hn]] := target_at_some ts xs j t x (esym hs) hat.
  rewrite (rotseq_set_nth _ x) // (hn x).
  rewrite /slot_tw /stw hr.
  rewrite /qpost.
  rewrite set_heap_commut // set_heap_contract.
  reflexivity.
- have hov := target_at_none_size ts xs j (esym hs) hat.
  by rewrite (rotseq_oversize _ _ _ _ hov).
Qed.

Lemma useq_size n xs : xs \in dinsupp (useq n) -> size xs = n.
Proof.
elim: n xs => [|n ih] xs.
- by rewrite useq_0 => /in_dunit ->.
- rewrite useq_S => /dinsupp_dlet [x _ /dinsupp_dlet [xs' hxs' hq]].
  by rewrite (in_dunit hq) /= (ih xs' hxs').
Qed.

Definition qguard (h : heap) : bool :=
  [&& ~~ get_heap h open_pre.done_loc,
      ~~ get_heap h open_pre.initialized_loc,
      ~~ get_heap h open_pre.revealed_loc,
      (size ts <= p)%nat, uniq ts & all target_class ts].

Lemma query_pr h :
  Pr_code (resolve G (mkopsig open_pre.OQUERY 'unit ('list (th_N T))) tt) h =
  if qguard h then
    match get_heap h (open_pre.pp_loc T) with
    | Some pp => \dlet_(xs <- useq (size ts)) dunit (qimg ts pp xs, qpost h xs)
    | None => \dlet_(pp <- Pr_fst (th_dPP T)) \dlet_(xs <- useq (size ts))
        dunit (qimg ts pp xs,
          qpost (set_heap h (open_pre.pp_loc T) (Some pp)) xs)
    end
  else dnull.
Proof.
have he : resolve G (mkopsig open_pre.OQUERY 'unit ('list (th_N T))) tt =
  (done ← get open_pre.done_loc ;; #assert ~~ done ;;
   initialized ← get open_pre.initialized_loc ;; #assert ~~ initialized ;;
   revealed ← get open_pre.revealed_loc ;; #assert ~~ revealed ;;
   #assert (size ts <= p)%nat ;;
   #assert uniq ts ;;
   #assert all target_class ts ;;
   pp ← open_pre.get_pp T ;;
   xs ← sample_seq open_pre.node_sampler (size ts) ;;
   #put open_pre.targets_loc := xs ;;
   #put open_pre.initialized_loc := true ;;
   ret [seq th_eval T pp tx.1 (encode tx.2) | tx <- zip ts xs]) by simplify_linking.
rewrite he /qguard Pr_code_get.
case: (get_heap h open_pre.done_loc) => /=; first by rewrite Pr_code_fail.
rewrite Pr_code_get.
case: (get_heap h open_pre.initialized_loc) => /=; first by rewrite Pr_code_fail.
rewrite Pr_code_get.
case: (get_heap h open_pre.revealed_loc) => /=; first by rewrite Pr_code_fail.
case: (size ts <= p)%nat => /=; last by rewrite Pr_code_fail.
case: (uniq ts) => /=; last by rewrite Pr_code_fail.
case: (all target_class ts) => /=; last by rewrite Pr_code_fail.
rewrite /open_pre.get_pp Pr_code_get.
case: (get_heap h (open_pre.pp_loc T)) => [pp|] /=.
- rewrite Pr_code_fst.
  apply: eq_dlet => xs.
  by rewrite Pr_code_put Pr_code_put Pr_code_ret.
- rewrite bind_assoc (Pr_code_fst (prog_valid (th_dPP T))).
  apply: eq_dlet => pp.
  rewrite /= Pr_code_put Pr_code_fst.
  apply: eq_dlet => xs.
  by rewrite Pr_code_put Pr_code_put Pr_code_ret.
Qed.

Definition Dq (PPd : {distr (th_PP T) / R}) (h0f : th_PP T -> heap) :
    {distr (seq (th_N T) * heap) / R} :=
  \dlet_(pp <- PPd) \dlet_(xs <- useq (size ts))
    dunit (qimg ts pp xs, qpost (h0f pp) xs).

Lemma Dq_inv PPd h0f :
  (forall pp, pp \in dinsupp PPd ->
    get_heap (h0f pp) (open_pre.pp_loc T) = Some pp) ->
  dmargin (tw_pair twist) (Dq PPd h0f) = Dq PPd h0f.
Proof.
move=> hpp.
rewrite /Dq dmargin_dlet_ext.
apply: distr_ext; apply: eq_in_dlet => // pp hin z.
rewrite dmargin_dlet_ext.
have e1 : \dlet_(xs <- useq (size ts))
    dmargin (tw_pair twist) (dunit (qimg ts pp xs, qpost (h0f pp) xs)) =
  \dlet_(xs <- useq (size ts))
    dunit (qimg ts pp (rotseq (slot_tw pp) j xs),
           qpost (h0f pp) (rotseq (slot_tw pp) j xs)).
{ apply: distr_ext; apply: eq_in_dlet => // xs hxs z'.
  rewrite dmarginE dlet_unit_ext /tw_pair /=.
  rewrite (twist_qpost (h0f pp) pp xs (hpp pp hin) (useq_size _ _ hxs)).
  by rewrite /slot_tw qimg_rot. }
rewrite e1.
have e2 := dlet_dmargin_ext (rotseq (slot_tw pp) j) (useq (size ts))
  (fun xs => dunit (qimg ts pp xs, qpost (h0f pp) xs)).
rewrite (useq_rot (slot_tw pp) j (size ts) (stw_inj pp ts j)) in e2.
by rewrite -e2.
Qed.

Lemma qpost_bad h0 xs : slot_bad (qpost h0 xs) = slot_bad h0.
Proof.
by rewrite /slot_bad /qpost !get_set_heap_neq.
Qed.

Lemma Dq_support_bad PPd h0f h :
  (forall pp, slot_bad (h0f pp) = slot_bad h) ->
  forall q, q \in dinsupp (Dq PPd h0f) -> bad_pair slot_bad q = slot_bad h.
Proof.
move=> hb q.
rewrite /Dq => /dinsupp_dlet [pp _ /dinsupp_dlet [xs _ hq]].
by rewrite (in_dunit hq) /bad_pair /= qpost_bad hb.
Qed.

Lemma Dq_equi PPd h0f h :
  (forall pp, pp \in dinsupp PPd ->
    get_heap (h0f pp) (open_pre.pp_loc T) = Some pp) ->
  (forall pp, slot_bad (h0f pp) = slot_bad h) ->
  ndist (bad_pair slot_bad) (Dq PPd h0f) =
  dmargin (tw_pair twist) (ndist (bad_pair slot_bad) (Dq PPd h0f)).
Proof.
move=> hpp hb.
have hs := Dq_support_bad PPd h0f h hb.
case hbad: (slot_bad h).
- have hall : forall q, q \in dinsupp (Dq PPd h0f) -> bad_pair slot_bad q.
  { by move=> q hq; rewrite (hs q hq). }
  by rewrite (ndist_all_bad _ _ hall) dmarginE dlet_null_ext.
- have e : ndist (bad_pair slot_bad) (Dq PPd h0f) = Dq PPd h0f.
  { apply: ndist_none_bad => q hq.
    by rewrite (hs q hq) hbad. }
  by rewrite e (Dq_inv PPd h0f hpp).
Qed.

Lemma query_equi h :
  slot_inv T ts h ->
  ndist (bad_pair slot_bad)
    (Pr_code (resolve G (mkopsig open_pre.OQUERY 'unit ('list (th_N T))) tt)
      (twist h)) =
  dmargin (tw_pair twist) (ndist (bad_pair slot_bad)
    (Pr_code (resolve G (mkopsig open_pre.OQUERY 'unit ('list (th_N T))) tt) h)).
Proof.
move=> [hi0 hi1].
rewrite !query_pr.
have hq : qguard (twist h) = qguard h.
{ rewrite /qguard.
  rewrite (twist_get_other T encode ts j open_pre.done_loc h) //.
  rewrite (twist_get_other T encode ts j open_pre.initialized_loc h) //.
  by rewrite (twist_get_other T encode ts j open_pre.revealed_loc h). }
rewrite hq.
case hg: (qguard h); last by rewrite ndist_null dmarginE dlet_null_ext.
move: hg => /andP [_ /andP [hin _]].
have hin' : get_heap h open_pre.initialized_loc = false by exact: negbTE hin.
rewrite (twist_empty T encode ts j h (hi0 hin')).
case hpp: (get_heap h (open_pre.pp_loc T)) => [pp|].
- have e : (\dlet_(xs <- useq (size ts)) dunit (qimg ts pp xs, qpost h xs)) =
    Dq (dunit pp) (fun _ => h) by rewrite /Dq dlet_unit_ext.
  rewrite e.
  apply: Dq_equi => // pp' hp'.
  by rewrite (in_dunit hp') hpp.
- apply: (Dq_equi (Pr_fst (th_dPP T))
    (fun pp => set_heap h (open_pre.pp_loc T) (Some pp)) h).
  + by move=> pp' _; rewrite get_set_heap_eq.
  + by move=> pp'; rewrite /slot_bad get_set_heap_neq.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Preservation of the slot invariant and monotonicity of the bad event *)

Lemma odist_supp (U : choiceType) (o : option (U * heap)) q :
  q \in dinsupp (odist o) -> o = Some q.
Proof.
case: o => [q'|] /=.
- by move/in_dunit => ->.
- by rewrite in_dinsupp dnullE eqxx.
Qed.

Lemma slot_inv_set_other (l : Location) v h :
  open_pre.initialized_loc.1 != l.1 -> open_pre.targets_loc.1 != l.1 ->
  (open_pre.pp_loc T).1 != l.1 ->
  slot_inv T ts h -> slot_inv T ts (set_heap h l v).
Proof.
move=> h1 h2 h3 [i0 i1]; rewrite /slot_inv !get_set_heap_neq //.
Qed.

Lemma slot_bad_set_other (l : Location) v h :
  open_pre.opened_loc.1 != l.1 ->
  slot_bad (set_heap h l v) = slot_bad h.
Proof. by move=> hl; rewrite /slot_bad get_set_heap_neq. Qed.

Definition step_ok (o : opsig) (x : src o) : Prop :=
  forall h, forall q, q \in dinsupp (Pr_code (resolve G o x) h) ->
    (slot_inv T ts h -> slot_inv T ts q.2) /\ (slot_bad h -> slot_bad q.2).

Lemma reveal_ok : step_ok (mkopsig open_pre.OREVEAL 'unit (th_PP T)) tt.
Proof.
move=> h q; rewrite reveal_pr => /odist_supp.
rewrite /reveal_res.
case: (get_heap h open_pre.done_loc) => //.
case: (get_heap h open_pre.initialized_loc) => //.
case: (get_heap h (open_pre.pp_loc T)) => [pp|] // [<-] /=.
split.
- exact: slot_inv_set_other.
- by rewrite slot_bad_set_other.
Qed.

Lemma open_ok j' : step_ok (mkopsig open_pre.OOPEN 'nat dspr.node) j'.
Proof.
move=> h q; rewrite open_pr => /odist_supp.
rewrite /open_res.
case: (get_heap h open_pre.done_loc) => //.
case: (get_heap h open_pre.initialized_loc) => //.
case: (get_heap h open_pre.revealed_loc) => //.
case: (open_pre.target_at T ts _ j') => [[t x]|] // [<-] /=.
split.
- exact: slot_inv_set_other.
- rewrite /slot_bad get_set_heap_eq mem_rcons inE => ->.
  by rewrite orbT.
Qed.

Lemma eval_ok tm : step_ok (mkopsig EVAL (th_T T × th_M T) (th_N T)) tm.
Proof.
case: tm => t m h q; rewrite eval_pr.
case hpp: (get_heap h (open_pre.pp_loc T)) => [pp|].
- move/odist_supp; rewrite /eval_res.
  case: (orb (get_heap h open_pre.done_loc) (target_class t)) => // [[<-]] /=.
  by split.
- case: (orb (get_heap h open_pre.done_loc) (target_class t)).
  + by rewrite in_dinsupp dnullE eqxx.
  + move/dinsupp_dlet => [pp' _ hq].
    rewrite (in_dunit hq) /=.
    split.
    * move=> [i0 i1].
      have hin : get_heap h open_pre.initialized_loc = false.
      { case hi: (get_heap h open_pre.initialized_loc) => //.
        by have [hs _] := i1 hi; rewrite hpp in hs. }
      rewrite /slot_inv.
      rewrite (get_set_heap_neq _ _ _ open_pre.initialized_loc) //.
      rewrite (get_set_heap_neq _ _ _ open_pre.targets_loc) //.
      split.
      - exact: i0.
      - by move=> hi; rewrite hin in hi.
    * by rewrite slot_bad_set_other.
Qed.

Lemma qpost_inv h0 xs pp :
  get_heap h0 (open_pre.pp_loc T) = Some pp -> size xs = size ts ->
  slot_inv T ts (qpost h0 xs).
Proof.
move=> hp hsz.
have hi : get_heap (qpost h0 xs) open_pre.initialized_loc = true
  by rewrite /qpost get_set_heap_eq.
have ht : get_heap (qpost h0 xs) open_pre.targets_loc = xs
  by rewrite /qpost get_set_heap_neq // get_set_heap_eq.
have hq : get_heap (qpost h0 xs) (open_pre.pp_loc T) = Some pp
  by rewrite /qpost !get_set_heap_neq.
rewrite /slot_inv hi ht hq; split.
- by [].
- by move=> _; split.
Qed.

Lemma query_ok : step_ok (mkopsig open_pre.OQUERY 'unit ('list (th_N T))) tt.
Proof.
move=> h q; rewrite query_pr.
case: (qguard h); last by rewrite in_dinsupp dnullE eqxx.
case hpp: (get_heap h (open_pre.pp_loc T)) => [pp|].
- move/dinsupp_dlet => [xs hxs hq].
  rewrite (in_dunit hq) /=.
  split.
  + move=> _; exact: (qpost_inv h xs pp hpp (useq_size _ _ hxs)).
  + by rewrite qpost_bad.
- move/dinsupp_dlet => [pp _ /dinsupp_dlet [xs hxs hq]].
  rewrite (in_dunit hq) /=.
  split.
  + move=> _.
    apply: (qpost_inv _ xs pp _ (useq_size _ _ hxs)).
    by rewrite get_set_heap_eq.
  + by rewrite qpost_bad slot_bad_set_other.
Qed.

Lemma prefix_equi (o : opsig) (x : src o) :
  fhas (open_pre.I_prefix T) o -> forall h, slot_inv T ts h ->
  ndist (bad_pair slot_bad) (Pr_code (resolve G o x) (twist h)) =
  dmargin (tw_pair twist) (ndist (bad_pair slot_bad) (Pr_code (resolve G o x) h)).
Proof.
destruct o as [id [S V]] => hx h hinv.
fmap_invert hx.
- case: x.
  have := query_equi h hinv.
  by [].
- case: x.
  rewrite !reveal_pr.
  exact: det_equi _ _ _ (reveal_equi h).
- have := open_pr x (twist h).
  have := open_pr x h.
  move=> e1 e2.
  rewrite e1 e2.
  exact: open_equi x h hinv.
- case: x => t m.
  exact: eval_equi t m h hinv.
Qed.

Lemma prefix_ok (o : opsig) (x : src o) :
  fhas (open_pre.I_prefix T) o -> step_ok o x.
Proof.
destruct o as [id [S V]] => hx.
fmap_invert hx.
- case: x; exact: query_ok.
- case: x; exact: reveal_ok.
- exact: open_ok.
- case: x => t m; exact: eval_ok (t, m).
Qed.

Lemma adv_loc_neq (LA : Locations) :
  fseparate LA (open_pre.locations T) ->
  forall l, fhas LA l ->
    [&& (open_pre.pp_loc T).1 != l.1, open_pre.initialized_loc.1 != l.1,
        open_pre.targets_loc.1 != l.1, open_pre.opened_loc.1 != l.1 &
        open_pre.revealed_loc.1 != l.1].
Proof.
move=> hsep l hl.
have hn := notin_has_separate _ _ _ hl hsep.
rewrite /open_pre.locations domm_mkfmap !inE /= !negb_or in hn.
move: hn => /andP [h1 /andP [h2 /andP [h3 /andP [h4 /andP [h5 _]]]]].
apply/and5P; split; by rewrite eq_sym.
Qed.

Section Run.
Context (LA : Locations) (hsep : fseparate LA (open_pre.locations T)).

Lemma adv_get h l : fhas LA l -> get_heap (twist h) l = get_heap h l.
Proof.
move=> hl; case/and5P: (adv_loc_neq LA hsep l hl) => _ _ h3 _ _.
apply: twist_get_other; by rewrite eq_sym.
Qed.

Lemma adv_set h l v :
  fhas LA l -> twist (set_heap h l v) = set_heap (twist h) l v.
Proof.
move=> hl; case/and5P: (adv_loc_neq LA hsep l hl) => h1 _ h3 _ _.
exact: twist_set_other.
Qed.

Lemma adv_bad h l v :
  fhas LA l -> slot_bad (set_heap h l v) = slot_bad h.
Proof.
move=> hl; case/and5P: (adv_loc_neq LA hsep l hl) => _ _ _ h4 _.
exact: slot_bad_set_other.
Qed.

Lemma adv_inv h l v :
  fhas LA l -> slot_inv T ts h -> slot_inv T ts (set_heap h l v).
Proof.
move=> hl; case/and5P: (adv_loc_neq LA hsep l hl) => h1 h2 h3 _ _.
exact: slot_inv_set_other.
Qed.

Lemma open_pre_defer_run (U : choiceType) (c : raw_code U) :
  valid_code LA (open_pre.I_prefix T) c ->
  ndist (bad_pair slot_bad) (Pr_code (code_link c G) empty_heap) =
  dmargin (tw_pair twist) (ndist (bad_pair slot_bad)
    (Pr_code (code_link c G) empty_heap)).
Proof.
move=> vc.
have hinv0 : slot_inv T ts empty_heap.
{ rewrite /slot_inv !get_empty_heap; split; by []. }
have h0 : twist empty_heap = empty_heap.
{ apply: twist_empty; by rewrite get_empty_heap. }
have := @defer_equi G (open_pre.I_prefix T) LA twist slot_bad (slot_inv T ts)
  (twist_bad T encode ts j)
  (fun h l hl => adv_get h l hl)
  (fun h l v hl => adv_set h l v hl)
  (fun h l v hl => adv_bad h l v hl)
  (fun h l v hl hi => adv_inv h l v hl hi)
  (fun o x ho h hi => prefix_equi o x ho h hi)
  (fun o x ho h hi q hq => (prefix_ok o x ho h q hq).1 hi)
  (fun o x ho h hb q hq => (prefix_ok o x ho h q hq).2 hb)
  U c vc empty_heap hinv0.
by rewrite h0.
Qed.

End Run.

End Oracles.
