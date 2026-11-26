(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.fiber_perm

    A permutation of a finite type that preserves a function and rotates every
    fibre as one cycle. Its iterates visit each fibre point equally often over
    any multiple of the fibre size, which turns invariance under the
    permutation into an average over the fibre. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr.
From mathcomp Require Import reals.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Close Scope Z_scope.
#[local] Open Scope ring_scope.

Section FiberPerm.
Context (X : finType) (Y : eqType) (f : X -> Y).

Definition fiber_next (x : X) : X :=
  nth x (fiber f (f x)) ((index x (fiber f (f x))).+1 %% size (fiber f (f x))).

Lemma fiber_size_pos x : (0 < size (fiber f (f x)))%nat.
Proof.
rewrite lt0n; apply/negP => /eqP h0.
have h := fiber_self X Y f x.
by move: h; rewrite (size0nil h0).
Qed.

Lemma fiber_next_image x : f (fiber_next x) = f x.
Proof.
rewrite /fiber_next.
have hs := fiber_size_pos x.
have hin : nth x (fiber f (f x)) ((index x (fiber f (f x))).+1 %%
    size (fiber f (f x))) \in fiber f (f x).
{ apply: mem_nth.
  by rewrite ltn_mod. }
by move: hin; rewrite mem_fiber => /eqP.
Qed.

Lemma cyc_succ (n a : nat) :
  (a < n)%nat -> (a.+1 %% n = if a.+1 == n then 0%nat else a.+1)%nat.
Proof.
move=> ha.
case: (a.+1 =P n) => [->|hne].
- by rewrite modnn.
- rewrite modn_small //.
  by rewrite ltn_neqAle ha andbT; apply/eqP.
Qed.

Lemma cyc_succ_inj (n a b : nat) :
  (a < n)%nat -> (b < n)%nat -> (a.+1 %% n = b.+1 %% n)%nat -> a = b.
Proof.
move=> ha hb.
rewrite (cyc_succ n a ha) (cyc_succ n b hb).
case: ifP => ea; case: ifP => eb.
- by move=> _; apply: succn_inj; rewrite (eqP ea) (eqP eb).
- by move=> h; discriminate h.
- by move=> h; discriminate h.
- by move=> h; apply: succn_inj; exact: h.
Qed.

Lemma fiber_next_inj : injective fiber_next.
Proof.
move=> x x' he.
have hf : f x = f x'.
{ by rewrite -(fiber_next_image x) -(fiber_next_image x') he. }
move: he; rewrite /fiber_next -hf => he.
set L := fiber f (f x) in he.
have hu : uniq L := fiber_uniq X Y f (f x).
have hxL : x \in L by rewrite /L mem_fiber eqxx.
have hxL' : x' \in L by rewrite /L mem_fiber -hf eqxx.
have hi : (index x L < size L)%nat by rewrite index_mem.
have hi' : (index x' L < size L)%nat by rewrite index_mem.
have hn : (0 < size L)%nat := leq_trans (ltn0Sn _) hi.
have hm : ((index x L).+1 %% size L < size L)%nat by rewrite ltn_mod.
have hm' : ((index x' L).+1 %% size L < size L)%nat by rewrite ltn_mod.
rewrite (@set_nth_default _ L x x' _ hm') in he.
have he2 : (nth x L ((index x L).+1 %% size L) == nth x L ((index x' L).+1 %% size L)).
{ exact/eqP/he. }
rewrite (nth_uniq x hm hm' hu) in he2.
have := cyc_succ_inj (size L) _ _ hi hi' (eqP he2).
move=> e.
by rewrite -(nth_index x hxL) -(nth_index x hxL') e.
Qed.

Lemma fiber_next_iter x k :
  iter k fiber_next x =
  nth x (fiber f (f x))
    ((index x (fiber f (f x)) + k) %% size (fiber f (f x))).
Proof.
elim: k => [|k ih].
- have hi : (index x (fiber f (f x)) < size (fiber f (f x)))%nat
    by rewrite index_mem mem_fiber eqxx.
  by rewrite addn0 modn_small // nth_index // mem_fiber eqxx.
- rewrite iterS ih.
  set L := fiber f (f x).
  set y := nth x L ((index x L + k) %% size L).
  have hn : (0 < size L)%nat by exact: fiber_size_pos.
  have hm : ((index x L + k) %% size L < size L)%nat by rewrite ltn_mod.
  have hyL : y \in L by apply: mem_nth.
  have hfy : f y = f x by move: hyL; rewrite /L mem_fiber => /eqP.
  rewrite /fiber_next hfy -/L.
  have hidx : index y L = ((index x L + k) %% size L)%nat.
  { rewrite /y index_uniq //.
    exact: fiber_uniq. }
  rewrite hidx.
  have e : ((((index x L + k) %% size L).+1) %% size L =
      (index x L + k.+1) %% size L)%nat.
  { by rewrite addnS -addn1 modnDml addn1. }
  rewrite e.
  have hm2 : ((index x L + k.+1) %% size L < size L)%nat by rewrite ltn_mod.
  by rewrite (@set_nth_default _ L x y _ hm2).
Qed.

Lemma fiber_next_period x :
  iter (size (fiber f (f x))) fiber_next x = x.
Proof.
rewrite fiber_next_iter.
set L := fiber f (f x).
have hi : (index x L < size L)%nat by rewrite index_mem /L mem_fiber eqxx.
by rewrite modnDr modn_small // nth_index // /L mem_fiber eqxx.
Qed.

Lemma fiber_next_iter_mul x c :
  iter (c * size (fiber f (f x))) fiber_next x = x.
Proof.
elim: c => [|c ih]; first by [].
by rewrite mulSn iterD ih fiber_next_period.
Qed.

Lemma fiber_next_iterD x k c :
  iter (k + c * size (fiber f (f x))) fiber_next x = iter k fiber_next x.
Proof. by rewrite iterD fiber_next_iter_mul. Qed.

Lemma fiber_next_reach x1 x2 :
  x2 \in fiber f (f x1) -> exists k, iter k fiber_next x1 = x2.
Proof.
move=> h2.
set L := fiber f (f x1).
have hn : (0 < size L)%nat by exact: fiber_size_pos.
have hi1 : (index x1 L < size L)%nat by rewrite index_mem /L mem_fiber eqxx.
have hi2 : (index x2 L < size L)%nat by rewrite index_mem.
exists (index x2 L + (size L - index x1 L))%nat.
rewrite fiber_next_iter -/L.
have e : ((index x1 L + (index x2 L + (size L - index x1 L))) %% size L =
    index x2 L)%nat.
{ have -> : (index x1 L + (index x2 L + (size L - index x1 L)) =
      index x2 L + size L)%nat by rewrite addnCA (subnKC (ltnW hi1)).
  by rewrite modnDr modn_small. }
by rewrite e nth_index.
Qed.

Section Orbit.
Context (S : comPzRingType) (Phi : X -> S).

Lemma fiber_next_orbit_one x :
  \sum_(0 <= k < size (fiber f (f x))) Phi (iter k fiber_next x) =
  \sum_(y <- fiber f (f x)) Phi y.
Proof.
set L := fiber f (f x).
set n := size L.
have hn : (0 < n)%nat by exact: fiber_size_pos.
have hi : (index x L < n)%nat by rewrite index_mem /L mem_fiber eqxx.
have e1 : \sum_(0 <= k < n) Phi (iter k fiber_next x) =
    \sum_(0 <= k < n)
      Phi (nth x L (modn (index x L + k) n)).
{ by apply: eq_bigr => k _; rewrite fiber_next_iter. }
rewrite e1.
have hu1 : uniq [seq modn (index x L + k) n | k <- iota 0 n].
{ rewrite map_inj_in_uniq; last exact: iota_uniq.
  move=> k k' hk hk' he.
  move: hk hk'; rewrite !mem_iota !add0n => /andP [_ hk] /andP [_ hk'].
  have h2 : (k == k' %[mod n]).
  { rewrite -(eqn_modDl (index x L)).
    by apply/eqP; exact: he. }
  by apply/eqP; rewrite -(modn_small hk) -(modn_small hk'); exact: h2. }
have hsub : {subset [seq modn (index x L + k) n | k <- iota 0 n] <= iota 0 n}.
{ move=> m /mapP [k _ ->]; rewrite mem_iota add0n leq0n /=.
  by rewrite ltn_mod. }
have hsz : (size (iota 0 n) <= size [seq modn (index x L + k) n | k <- iota 0 n])%nat.
{ by rewrite size_map. }
have heq := (uniq_min_size hu1 hsub hsz).2.
have hperm := uniq_perm hu1 (iota_uniq 0 n) heq.
have e2 : \sum_(0 <= k < n) Phi (nth x L (modn (index x L + k) n)) =
    \sum_(m <- iota 0 n) Phi (nth x L m).
{ rewrite /index_iota subn0.
  rewrite -(big_map (fun k => modn (index x L + k) n) xpredT
    (fun m => Phi (nth x L m))).
  by apply: perm_big. }
rewrite e2 (big_nth x) /index_iota subn0.
by [].
Qed.
Lemma fiber_next_orbit_sum x c :
  \sum_(0 <= k < c * size (fiber f (f x))) Phi (iter k fiber_next x) =
  c%:R * \sum_(y <- fiber f (f x)) Phi y.
Proof.
set n := size (fiber f (f x)).
elim: c => [|c ih].
- by rewrite mul0n big_geq // mul0r.
- have hle : (c * n <= c.+1 * n)%nat by rewrite leq_mul2r leqnSn orbT.
  rewrite (big_cat_nat (leq0n _) hle) ih.
  have e : (c.+1 * n)%nat = (n + c * n)%nat by rewrite mulSn.
  have h2 : \sum_(c * n <= k < c.+1 * n) Phi (iter k fiber_next x) =
      \sum_(0 <= k < n) Phi (iter k fiber_next x).
  { rewrite e addnC.
    rewrite -{1}[(c * n)%nat]add0n big_addn.
    rewrite addKn.
    apply: eq_bigr => k _.
    by rewrite fiber_next_iterD. }
  rewrite h2 fiber_next_orbit_one.
  by rewrite -addn1 natrD mulrDl mul1r.
Qed.

End Orbit.

End FiberPerm.
