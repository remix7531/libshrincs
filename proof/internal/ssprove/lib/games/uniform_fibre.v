(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.uniform_fibre

    A joint law that is invariant under a cyclic rotation inside each fibre
    is the marginal followed by a uniform draw from the fibre. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.byte_sampling.
From mathcomp Require Import reals distr realsum.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Close Scope Z_scope.
#[local] Open Scope ring_scope.

Section UniformFibre.
Context (S X : choiceType) (sg : S -> X -> X) (fib : S -> seq X)
  (nu : {distr (S * X) / R}).
Context (hu : forall s, uniq (fib s))
  (hsupp : forall s x, nu (s, x) != 0 -> x \in fib s)
  (hcl : forall s x, x \in fib s -> sg s x \in fib s)
  (hcyc : forall s x1 x2, x1 \in fib s -> x2 \in fib s ->
    exists k, iter k (sg s) x1 = x2)
  (hinv : forall s x, x \in fib s -> nu (s, sg s x) = nu (s, x)).

Lemma uf_const s x1 x2 :
  x1 \in fib s -> x2 \in fib s -> nu (s, x1) = nu (s, x2).
Proof.
move=> h1 h2.
have [k hk] := hcyc s x1 x2 h1 h2.
rewrite -hk.
have hiter : forall k, iter k (sg s) x1 \in fib s /\ nu (s, iter k (sg s) x1) = nu (s, x1).
{ elim=> [|k' [ih1 ih2]] //=.
  split; first exact: hcl.
  by rewrite hinv // ih2. }
by case: (hiter k) => _ ->.
Qed.

Lemma uf_marginal s :
  dmargin fst nu s = \sum_(x <- fib s) nu (s, x).
Proof.
rewrite dmargin_psumE.
rewrite (psum_finseq (r := [seq (s, x) | x <- fib s])).
- have hinj : injective (fun x : X => (s, x)) by move=> a b [] .
  by rewrite (map_inj_uniq hinj) hu.
- move=> [s' x]; rewrite !inE /= => hne.
  have hs : s' == s.
  { by apply: contraTT hne => hn; rewrite (negbTE hn) mul0r eqxx. }
  rewrite hs mul1r in hne.
  apply/mapP; exists x; last by rewrite (eqP hs).
  rewrite (eqP hs) in hne.
  exact: hsupp hne.
- rewrite big_map.
  apply: eq_bigr => x _.
  by rewrite /= eqxx mul1r ger0_norm ?ge0_mu.
Qed.

Lemma uf_point s x :
  nu (s, x) = dmargin fst nu s * (drat (fib s) : {distr X / R}) x.
Proof.
rewrite drat1E (count_uniq_mem _ (hu s)).
case hx: (x \in fib s); last first.
- have : nu (s, x) = 0.
  { apply/eqP; rewrite -[_ == 0]negbK; apply/negP => hne.
    by move: (hsupp s x hne); rewrite hx. }
  by move=> ->; rewrite (_ : false%:R = 0 :> R) ?mul0r ?mulr0 //.
- have hsz : (0 < size (fib s))%nat by move: hx; case: (fib s) => [|a l] //.
  have hn : (size (fib s))%:R != 0 :> R by rewrite pnatr_eq0 -lt0n.
  rewrite uf_marginal.
  have e : \sum_(y <- fib s) nu (s, y) = nu (s, x) * (size (fib s))%:R.
  { transitivity (\sum_(y <- fib s) nu (s, x)).
    - apply: eq_big_seq => y hy.
      exact: uf_const hy hx.
    - by rewrite big_const_seq count_predT iter_addr addr0 -mulr_natr. }
  rewrite e (_ : true%:R = 1 :> R) // div1r -mulrA mulfV // mulr1.
  reflexivity.
Qed.

Lemma uniform_fibre :
  nu = \dlet_(s <- dmargin fst nu)
    \dlet_(x <- (drat (fib s) : {distr X / R})) dunit (s, x).
Proof.
have hp (d : {distr X / R}) (a y : S) (x : X) :
    (\dlet_(z <- d) dunit (a, z)) (y, x) = (a == y)%:R * d x.
{ case: (a =P y) => [<-|hne].
  - rewrite mul1r -dmarginE.
    apply: byte_sampling.dmargin_inj_at.
    by move=> u v [].
  - rewrite mul0r.
    apply: dlet_eq0 => z _.
    apply/eqP => [[he _]].
    exact: hne he. }
apply: distr_ext => [[s x]].
rewrite dletE (psum_finseq (r := [:: s])).
- by [].
- move=> s'; rewrite !inE /= hp => hne.
  case he: (s' == s) => //.
  by move: hne; rewrite he mul0r mulr0 eqxx.
- rewrite big_seq1 hp eqxx mul1r ger0_norm ?mulr_ge0 ?ge0_mu //.
  exact: uf_point.
Qed.

End UniformFibre.
