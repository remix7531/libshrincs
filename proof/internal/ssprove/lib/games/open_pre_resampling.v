(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_resampling

    Finite-fiber averaging when the seed and target tweak depend on the
    transcript. The signed baseline is subtracted before the positive part. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre.
From mathcomp Require Import reals distr realsum.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Close Scope Z_scope.
#[local] Open Scope ring_scope.

Lemma open_pre_countable_family (X : finType) (Y : eqType)
    (S : choiceType) (mu : {distr S / R}) (f : S -> X -> Y)
    (output : S -> Y) (candidate : S -> X) (opened : S -> bool) :
  (\dlet_(s <- mu) dunit ((~~ opened s) && (f s (candidate s) == output s))) true <=
    Num.max 0
      ((\dlet_(s <- mu)
          decision_measure X Y (f s) true (output s) (candidate s) (opened s)) true -
       (\dlet_(s <- mu)
          decision_measure X Y (f s) false (output s) (candidate s) (opened s)) true) +
    3 * (\dlet_(s <- mu)
      collision_measure X Y (f s) (output s) (candidate s) (opened s)) true.
Proof.
pose u s := (dunit ((~~ opened s) && (f s (candidate s) == output s))
  : {distr bool / R}).
pose d b s := decision_measure X Y (f s) b (output s) (candidate s) (opened s).
pose c s := collision_measure X Y (f s) (output s) (candidate s) (opened s).
have hs s : u s true + d false s true <= d true s true + 3 * c s true.
{ rewrite /u /d /c dunit1E eqb_id.
  rewrite collision_measure_probability /decision_measure
    !fiber_uniform_probability.
  have h := fiber_open_pre_signed X Y (f s) (output s) (candidate s) (opened s).
  rewrite /fiber_open_pre /fiber_dspr in h.
  rewrite -lerBrDr addrAC.
  exact: h. }

pose w (v : S -> {distr bool / R}) s := mu s * v s true.
have hn v s : 0 <= w v s by rewrite /w mulr_ge0 ?ge0_mu.
have hsum v : summable (w v) by exact: summable_mlet.
have ht : PosSum.psum (w u \+ w (d false)) <=
    PosSum.psum (w (d true) \+ (3 \*o w c)).
{ apply: le_psum.
  - move=> s; apply/andP; split.
    + exact: addr_ge0 (hn _ _) (hn _ _).
    + rewrite /w /=.
      have -> : mu s * d true s true + 3 * (mu s * c s true) =
          mu s * (d true s true + 3 * c s true) by ring.
      rewrite -mulrDr.
      apply: ler_wpM2l; first exact: ge0_mu.
      exact: hs.
  - apply: summableD; first exact: hsum.
    apply: summableZ.
    exact: hsum. }
rewrite psumD // in ht.
have hn3 s : 0 <= 3 * w c s by rewrite mulr_ge0 ?ler0n // hn.
have hsum3 : summable (3 \*o w c) by apply: summableZ; exact: hsum.
rewrite psumD // psumZ ?ler0n // in ht.

change ((\dlet_(s <- mu) u s) true <=
  Num.max 0 ((\dlet_(s <- mu) d true s) true -
    (\dlet_(s <- mu) d false s) true) +
  3 * (\dlet_(s <- mu) c s) true).
rewrite !dletE.
rewrite -lerBrDr addrAC in ht.
eapply le_trans; first exact: ht.
apply: lerD; last exact: lexx.
by rewrite Order.TotalTheory.le_max lexx orbT.
Qed.

(** Completing an image transcript with independent hidden preimages.
    Previously opened slots are fixed by the memo table. *)
Section FiberFill.
Context (X : finType) (Y : eqType) (f : nat -> X -> Y) (ys : nat -> Y).

Fixpoint fiber_fill (known : {fmap nat -> X}) (n : nat) :
    {distr {fmap nat -> X} / R} :=
  match n with
  | 0%nat => dunit emptym
  | n'.+1 =>
      \dlet_(xs <- fiber_fill known n')
        match getm known n' with
        | Some x => dunit (setm xs n' x)
        | None =>
            \dlet_(x <- (drat (fiber (f n') (ys n')) : {distr X / R}))
              dunit (setm xs n' x)
        end
  end.

Lemma fiber_fill_congr known known' n :
  (forall j, (j < n)%nat -> getm known j = getm known' j) ->
  fiber_fill known n = fiber_fill known' n.
Proof.
elim: n => [|n ih] h; first reflexivity.
rewrite /= (ih (fun j hj => h j (ltnW hj))).
apply: eq_dlet => xs.
by rewrite h.
Qed.

Lemma fiber_fill_open known n j :
  (j < n)%nat -> getm known j = None ->
  fiber_fill known n =
    \dlet_(x <- (drat (fiber (f j) (ys j)) : {distr X / R}))
      fiber_fill (setm known j x) n.
Proof.
elim: n => [|n ih] // hj hk.
move: hj; rewrite ltnS leq_eqVlt => /orP [/eqP he|hj].
- subst j.
  rewrite /= hk dlet_commut.
  apply: eq_dlet => x.
  rewrite /= setmE eqxx.
  suff -> : fiber_fill (setm known n x) n = fiber_fill known n by [].
  apply: fiber_fill_congr => k hk'.
  by rewrite setmE (ltn_eqF hk').
- rewrite /= (ih hj hk) dlet_dlet_ext.
  apply: eq_dlet => x.
  rewrite /=.
  apply: eq_dlet => xs.
  by rewrite setmE (gtn_eqF hj).
Qed.

Lemma fiber_fill_memo known n j x xs :
  fiber_fill known n xs != 0 -> (j < n)%nat -> getm known j = Some x ->
  getm xs j = Some x.
Proof.
elim: n xs => [|n ih] xs hs hj hk; first by rewrite ltn0 in hj.
rewrite /= -in_dinsupp in hs.
move/dinsupp_dlet: hs => [xs' hxs' hbody].
have hs' : fiber_fill known n xs' != 0 by rewrite -in_dinsupp.
move: hj; rewrite ltnS leq_eqVlt => /orP [/eqP he|hj].
- subst j.
  rewrite hk in hbody.
  move/in_dunit: hbody => ->.
  by rewrite setmE eqxx.
- have hx : exists z, xs = setm xs' n z.
  { case hn: (getm known n) hbody => [z|] hbody.
    - exists z.
      exact: in_dunit hbody.
    - move/dinsupp_dlet: hbody => [z hz hb].
      exists z.
      exact: in_dunit hb. }
  case: hx => z ->.
  rewrite setmE (ltn_eqF hj).
  exact: ih xs' hs' hj hk.
Qed.

Lemma fiber_fill_unopened known n j xs :
  fiber_fill known n xs != 0 -> (j < n)%nat -> getm known j = None ->
  exists x, getm xs j = Some x /\ f j x = ys j.
Proof.
move=> hs hj hk.
rewrite (fiber_fill_open known n j hj hk) -in_dinsupp in hs.
move/dinsupp_dlet: hs => [x hx hxs].
exists x; split.
- apply: (fiber_fill_memo (setm known j x) n j x xs _ hj _).
  + by rewrite -in_dinsupp.
  + by rewrite setmE eqxx.
- case he: (f j x == ys j).
  + by apply/eqP.
  + by move: hx; rewrite in_dinsupp fiber_uniform_point he mul0r eqxx.
Qed.

Lemma fiber_fill_mass known n :
  (forall j, (j < n)%nat -> (0 < size (fiber (f j) (ys j)))%nat) ->
  psum (fiber_fill known n) = 1.
Proof.
have hbind (A B : choiceType) (mu : {distr A / R})
    (k : A -> {distr B / R}) :
    psum mu = 1 -> (forall x, psum (k x) = 1) ->
    psum (\dlet_(x <- mu) k x) = 1.
{ move=> hm hk.
rewrite -pr_predT pr_dlet.
transitivity (\E_[mu] (fun _ => 1)).
- apply: eq_exp => x _.
by rewrite pr_predT hk.
- by rewrite exp_cst pr_predT hm mulr1.
} have hf j : (0 < size (fiber (f j) (ys j)))%nat ->
    psum (drat (fiber (f j) (ys j)) : {distr X / R}) = 1.
{ move=> hne.
rewrite (psum_finseq (r := fiber (f j) (ys j))).
- exact: fiber_uniq.
- move=> x hx.
apply: contraR hx => hx.
by rewrite drat1E (count_memPn hx) mul0r eqxx.
- transitivity (\sum_(x <- fiber (f j) (ys j))
    (size (fiber (f j) (ys j)))%:R^-1 : R).
+ apply: eq_big_seq => x hx.
rewrite ger0_norm ?ge0_mu //.
by rewrite drat1E (count_uniq_mem _ (fiber_uniq X Y (f j) (ys j))) hx /= mul1r.
+ rewrite big_const_seq count_predT iter_addr addr0 -mulr_natr.
by rewrite mulVf // pnatr_eq0 -lt0n.
} elim: n => [|n ih] hn.
- exact: Couplings.psum_SDistr_unit.
- rewrite /=.
apply: hbind.
+ apply: ih => j hj.
exact: hn j (ltnW hj).
+ move=> xs.
case: (getm known n) => [x|].
* exact: Couplings.psum_SDistr_unit.
* rewrite -pr_predT pr_dlet.
transitivity (\E_[drat (fiber (f n) (ys n))] (fun _ => 1) : R).
-- apply: eq_exp => x _.
by rewrite pr_dunit.
-- by rewrite exp_cst pr_predT (hf n (hn n (ltnSn n))) mulr1.
Qed.

Lemma fiber_fill_marginal (Z : choiceType) (k : option X -> {distr Z / R})
    known n j :
  (forall i, (i < n)%nat -> (0 < size (fiber (f i) (ys i)))%nat) ->
  (j < n)%nat -> getm known j = None ->
  (\dlet_(xs <- fiber_fill known n) k (getm xs j)) =
    (\dlet_(x <- (drat (fiber (f j) (ys j)) : {distr X / R})) k (Some x)).
Proof.
move=> hn hj hk.
rewrite (fiber_fill_open known n j hj hk) dlet_dlet_ext.
apply: eq_dlet => x.
transitivity (\dlet_(xs <- fiber_fill (setm known j x) n) k (Some x)).
- apply distr_ext => z.
  apply: eq_in_dlet; last by [].
  move=> xs hs z'.
  have hm := fiber_fill_memo (setm known j x) n j x xs.
  have hs' : fiber_fill (setm known j x) n xs != 0 by rewrite -in_dinsupp.
  have hk' : getm (setm known j x) j = Some x by rewrite setmE eqxx.
  by rewrite (hm hs' hj hk').
- apply distr_ext => z.
  by rewrite dletC pr_predT (fiber_fill_mass (setm known j x) n hn) mul1r.
Qed.

End FiberFill.

Lemma fiber_resample_bind (X : finType) (Y Z : choiceType) (f : X -> Y)
    (k : Y -> X -> {distr Z / R}) :
  (\dlet_(x <- (drat (enum X) : {distr X / R})) k (f x) x) =
    (\dlet_(y <- dmargin f (drat (enum X) : {distr X / R}))
      \dlet_(x <- (drat (fiber f y) : {distr X / R})) k y x).
Proof.
transitivity (\dlet_(yx <- (\dlet_(x <- (drat (enum X) : {distr X / R}))
    dunit (f x, x))) k yx.1 yx.2).
- by rewrite dlet_dlet_ext; apply: eq_dlet => x; rewrite dlet_unit_ext.
- rewrite (fiber_resample_joint X Y f) dlet_dlet_ext.
  apply: eq_dlet => y.
  by rewrite dlet_dlet_ext; apply: eq_dlet => x; rewrite dlet_unit_ext.
Qed.

Lemma fiber_fill_images_congr (X : finType) (Y : eqType)
    (f : nat -> X -> Y) (ys ys' : nat -> Y) known n :
  (forall j, (j < n)%nat -> ys j = ys' j) ->
  fiber_fill X Y f ys known n = fiber_fill X Y f ys' known n.
Proof.
elim: n => [|n ih] he; first reflexivity.
rewrite /= (ih (fun j hj => he j (ltnW hj))).
apply: eq_dlet => xs.
by rewrite he.
Qed.

Section FiberBatch.
Context (X : finType) (Y : choiceType) (f : nat -> X -> Y) (y0 : Y).

Fixpoint fiber_joint_batch (n : nat) :
    {distr ({fmap nat -> Y} * {fmap nat -> X}) / R} :=
  match n with
  | 0%nat => dunit (emptym, emptym)
  | n'.+1 =>
      \dlet_(yxs <- fiber_joint_batch n')
        \dlet_(x <- (drat (enum X) : {distr X / R}))
          dunit (setm yxs.1 n' (f n' x), setm yxs.2 n' x)
  end.

Fixpoint fiber_image_batch (n : nat) : {distr {fmap nat -> Y} / R} :=
  match n with
  | 0%nat => dunit emptym
  | n'.+1 =>
      \dlet_(ys <- fiber_image_batch n')
        \dlet_(y <- dmargin (f n') (drat (enum X) : {distr X / R}))
          dunit (setm ys n' y)
  end.

Definition fiber_image_at (ys : {fmap nat -> Y}) j := odflt y0 (getm ys j).

Lemma fiber_batch_resample n :
  fiber_joint_batch n =
    \dlet_(ys <- fiber_image_batch n)
      \dlet_(xs <- fiber_fill X Y f (fiber_image_at ys) emptym n)
        dunit (ys, xs).
Proof.
elim: n => [|n ih].
- by rewrite /= !dlet_unit_ext.
- rewrite /= ih !dlet_dlet_ext.
  apply: eq_dlet => ys.
  rewrite dlet_dlet_ext.
  under eq_dlet do rewrite dlet_unit_ext.
  have hf y : fiber_fill X Y f (fiber_image_at (setm ys n y)) emptym n =
      fiber_fill X Y f (fiber_image_at ys) emptym n.
  { apply: fiber_fill_images_congr => j hj.
    by rewrite /fiber_image_at setmE (ltn_eqF hj). }
  rewrite [in RHS]dlet_dlet_ext.
  under [in RHS]eq_dlet => y do
    rewrite dlet_unit_ext hf /fiber_image_at setmE eqxx /=.
  have hr xs := fiber_resample_bind X Y _ (f n)
    (fun y x => dunit (setm ys n y, setm xs n x)).
  cbn [fst snd].
  under eq_dlet do rewrite hr.
  rewrite dlet_commut.
  apply: eq_dlet => y.
  rewrite dlet_dlet_ext.
  apply: eq_dlet => xs.
  rewrite dlet_dlet_ext.
  apply: eq_dlet => x.
  by rewrite dlet_unit_ext.
Qed.

End FiberBatch.
