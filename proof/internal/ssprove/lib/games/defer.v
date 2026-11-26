(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.defer

    Distributions restricted to the outcomes without a bad event, and their
    behaviour under an equivariant transformation of the final state. These
    are the algebraic steps of an equivariance argument for adaptive code. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

(** The sub-distribution on the outcomes that are not bad. *)
Definition ndist {A : choiceType} (bad : A -> bool) (mu : {distr A / R}) :
    {distr A / R} :=
  \dlet_(a <- mu) (if bad a then dnull else dunit a : {distr A / R}).

Section Algebra.
Context {A B C : choiceType}.

Lemma ndist_dlet (bad : B -> bool) (mu : {distr A / R})
    (F : A -> {distr B / R}) :
  ndist bad (\dlet_(a <- mu) F a) = \dlet_(a <- mu) ndist bad (F a).
Proof. by rewrite /ndist dlet_dlet_ext. Qed.

Lemma dlet_dmargin_ext (f : A -> B) (mu : {distr A / R})
    (G : B -> {distr C / R}) :
  \dlet_(b <- dmargin f mu) G b = \dlet_(a <- mu) G (f a).
Proof.
rewrite dmarginE dlet_dlet_ext.
by apply: eq_dlet => a; rewrite dlet_unit_ext.
Qed.

Lemma dmargin_dlet_ext (f : B -> C) (mu : {distr A / R})
    (F : A -> {distr B / R}) :
  dmargin f (\dlet_(a <- mu) F a) = \dlet_(a <- mu) dmargin f (F a).
Proof.
rewrite dmarginE dlet_dlet_ext.
apply: eq_dlet => a.
by rewrite dmarginE.
Qed.

Lemma ndist_null (bad : A -> bool) : ndist bad dnull = dnull.
Proof. by rewrite /ndist dlet_null_ext. Qed.

(** Bad outcomes may be dropped in front of a continuation that cannot leave
    a bad outcome with a good one. *)
Lemma dlet_ndist (bad : A -> bool) (mu : {distr A / R})
    (F : A -> {distr B / R}) :
  (forall a, a \in dinsupp mu -> bad a -> F a = dnull) ->
  \dlet_(a <- mu) F a = \dlet_(a <- ndist bad mu) F a.
Proof.
move=> hF.
rewrite /ndist dlet_dlet_ext.
apply: distr_ext => z.
apply: eq_in_dlet => // a ha z'.
case hb: (bad a).
- by rewrite dlet_null_ext (hF a ha hb).
- by rewrite dlet_unit_ext.
Qed.

Lemma dinsupp_ndist (bad : A -> bool) (mu : {distr A / R}) a :
  a \in dinsupp (ndist bad mu) -> a \in dinsupp mu /\ ~~ bad a.
Proof.
rewrite /ndist => /dinsupp_dlet [a' ha' hq].
case hb: (bad a') in hq.
- by move: hq; rewrite dnullE eqxx.
- move: hq; rewrite dunit1E; case: (a' =P a) => [e|ne].
  + by move=> _; rewrite -e; split=> //; rewrite hb.
  + by rewrite /= eqxx.
Qed.

Lemma ndist_all_bad (bad : A -> bool) (mu : {distr A / R}) :
  (forall a, a \in dinsupp mu -> bad a) -> ndist bad mu = dnull.
Proof.
move=> h; apply: distr_ext => z.
rewrite /ndist dletE dnullE.
apply: psum_eq0 => a; case ha: (a \in dinsupp mu).
- by rewrite (h a ha) dnullE mulr0.
- by rewrite (dinsuppPn _ _ (introT negP (elimTF idP ha))) mul0r.
Qed.

Lemma ndist_none_bad (bad : A -> bool) (mu : {distr A / R}) :
  (forall a, a \in dinsupp mu -> ~~ bad a) -> ndist bad mu = mu.
Proof.
move=> h; rewrite /ndist.
transitivity (\dlet_(a <- mu) dunit a : {distr A / R}).
- apply: distr_ext; apply: eq_in_dlet => // a ha z.
  by rewrite (negbTE (h a ha)).
- apply: distr_ext; exact: dlet_dunit_id.
Qed.

End Algebra.

Definition bad_pair {U : choiceType} (Bad : heap -> bool) (q : U * heap) :
    bool := Bad q.2.
Definition tw_pair {U : choiceType} (Th : heap -> heap) (q : U * heap) :
    U * heap := (q.1, Th q.2).

Section Bind.
Context {A B : choiceType} (Bad : heap -> bool) (Th : heap -> heap).

Lemma ndist_bind_equi (mu0 mu1 : {distr (A * heap) / R})
    (F : A * heap -> {distr (B * heap) / R}) :
  ndist (bad_pair Bad) mu1 = dmargin (tw_pair Th) (ndist (bad_pair Bad) mu0) ->
  (forall q, bad_pair Bad q -> ndist (bad_pair Bad) (F q) = dnull) ->
  (forall q, q \in dinsupp (ndist (bad_pair Bad) mu0) ->
    ndist (bad_pair Bad) (F (tw_pair Th q)) =
    dmargin (tw_pair Th) (ndist (bad_pair Bad) (F q))) ->
  ndist (bad_pair Bad) (\dlet_(q <- mu1) F q) =
  dmargin (tw_pair Th) (ndist (bad_pair Bad) (\dlet_(q <- mu0) F q)).
Proof.
move=> h1 hbad hF.
rewrite ndist_dlet.
have e1 : \dlet_(q <- mu1) ndist (bad_pair Bad) (F q) =
    \dlet_(q <- ndist (bad_pair Bad) mu1) ndist (bad_pair Bad) (F q).
{ apply: dlet_ndist => q _ hq; exact: hbad. }
have e0 : \dlet_(q <- mu0) ndist (bad_pair Bad) (F q) =
    \dlet_(q <- ndist (bad_pair Bad) mu0) ndist (bad_pair Bad) (F q).
{ apply: dlet_ndist => q _ hq; exact: hbad. }
rewrite ndist_dlet e1 e0 h1 dlet_dmargin_ext.
rewrite dmargin_dlet_ext.
apply: distr_ext => z.
apply: eq_in_dlet => // q hq z'.
by rewrite (hF q hq).
Qed.

End Bind.

Section Equivariance.
Context (G : raw_package) (I : Interface) (LA : Locations).
Context (Theta : heap -> heap) (Bad : heap -> bool) (Inv : heap -> Prop).

Context (hT_bad : forall h, Bad (Theta h) = Bad h).
Context (hT_get : forall h l, fhas LA l -> get_heap (Theta h) l = get_heap h l).
Context (hT_set : forall h l v, fhas LA l ->
  Theta (set_heap h l v) = set_heap (Theta h) l v).
Context (hB_set : forall h l v, fhas LA l -> Bad (set_heap h l v) = Bad h).
Context (hI_set : forall h l v, fhas LA l -> Inv h -> Inv (set_heap h l v)).
Context (hOracle : forall (o : opsig) (x : src o), fhas I o ->
  forall h, Inv h ->
  ndist (bad_pair Bad) (Pr_code (resolve G o x) (Theta h)) =
  dmargin (tw_pair Theta) (ndist (bad_pair Bad) (Pr_code (resolve G o x) h))).
Context (hPres : forall (o : opsig) (x : src o), fhas I o ->
  forall h, Inv h -> forall q, q \in dinsupp (Pr_code (resolve G o x) h) ->
  Inv q.2).
Context (hMono : forall (o : opsig) (x : src o), fhas I o ->
  forall h, Bad h -> forall q, q \in dinsupp (Pr_code (resolve G o x) h) ->
  Bad q.2).

Lemma defer_mono (U : choiceType) (c : raw_code U) :
  valid_code LA I c ->
  forall h, Bad h -> forall q, q \in dinsupp (Pr_code (code_link c G) h) ->
  Bad q.2.
Proof.
move=> vc; elim: vc => [v|o x k ho hk ih|l k hl hk ih|l v k hl hk ih|op k hk ih] h hb q hq.
- by move: hq; cbn [code_link]; rewrite Pr_code_ret => /in_dunit ->.
- move: hq; cbn [code_link]; rewrite Pr_code_bind => /dinsupp_dlet [p hp hq].
  exact: (ih p.1 p.2 (hMono o x ho h hb p hp) q hq).
- by move: hq; cbn [code_link]; rewrite Pr_code_get => hq; exact: ih _ h hb q hq.
- move: hq; cbn [code_link]; rewrite Pr_code_put => hq.
  exact: ih (set_heap h l v) (etrans (hB_set h l v hl) hb) q hq.
- move: hq; cbn [code_link]; rewrite Pr_code_sample => /dinsupp_dlet [a ha hq].
  exact: ih a h hb q hq.
Qed.

Lemma defer_pres (U : choiceType) (c : raw_code U) :
  valid_code LA I c ->
  forall h, Inv h -> forall q, q \in dinsupp (Pr_code (code_link c G) h) ->
  Inv q.2.
Proof.
move=> vc; elim: vc => [v|o x k ho hk ih|l k hl hk ih|l v k hl hk ih|op k hk ih] h hi q hq.
- by move: hq; cbn [code_link]; rewrite Pr_code_ret => /in_dunit ->.
- move: hq; cbn [code_link]; rewrite Pr_code_bind => /dinsupp_dlet [p hp hq].
  exact: (ih p.1 p.2 (hPres o x ho h hi p hp) q hq).
- by move: hq; cbn [code_link]; rewrite Pr_code_get => hq; exact: ih _ h hi q hq.
- move: hq; cbn [code_link]; rewrite Pr_code_put => hq.
  exact: ih (set_heap h l v) (hI_set h l v hl hi) q hq.
- move: hq; cbn [code_link]; rewrite Pr_code_sample => /dinsupp_dlet [a ha hq].
  exact: ih a h hi q hq.
Qed.

Lemma defer_equi (U : choiceType) (c : raw_code U) :
  valid_code LA I c ->
  forall h, Inv h ->
  ndist (bad_pair Bad) (Pr_code (code_link c G) (Theta h)) =
  dmargin (tw_pair Theta) (ndist (bad_pair Bad) (Pr_code (code_link c G) h)).
Proof.
move=> vc; elim: vc => [v|o x k ho hk ih|l k hl hk ih|l v k hl hk ih|op k hk ih] h hI.
- cbn [code_link]; rewrite !Pr_code_ret /ndist !dlet_unit_ext /bad_pair /= hT_bad.
  case hb: (Bad h).
  + by rewrite dmarginE dlet_null_ext.
  + by rewrite dmarginE dlet_unit_ext.
- cbn [code_link]; rewrite !Pr_code_bind.
  apply: ndist_bind_equi.
  + exact: hOracle.
  + move=> q hq; apply: ndist_all_bad => a ha.
    exact: (defer_mono _ _ (hk q.1) q.2 hq a ha).
  + move=> q hq.
    have [hq1 hq2] := dinsupp_ndist _ _ _ hq.
    exact: (ih q.1 q.2 (hPres o x ho h hI q hq1)).
- by cbn [code_link]; rewrite !Pr_code_get (hT_get h l hl); exact: ih _ h hI.
- cbn [code_link]; rewrite !Pr_code_put -(hT_set h l v hl).
  exact: ih (set_heap h l v) (hI_set h l v hl hI).
- cbn [code_link]; rewrite !Pr_code_sample.
  rewrite ndist_dlet ndist_dlet dmargin_dlet_ext.
  apply: eq_dlet => a.
  exact: ih a h hI.
Qed.

End Equivariance.

Lemma pr_split_idx (Q : choiceType) (mu : {distr Q / R}) (E : pred Q)
    (c : Q -> nat) n :
  (forall q, E q -> (c q < n)%nat) ->
  \P_[mu] E = \sum_(j < n) \P_[mu] [pred q | E q && (c q == j)].
Proof.
move=> hE.
have hdis : forall p1 p2 x, p1 != p2 -> p1 \in iota 0 n -> p2 \in iota 0 n ->
    x \in [pred q | E q && (c q == p1)] ->
    x \notin [pred q | E q && (c q == p2)].
{ move=> p1 p2 x hne _ _; rewrite !inE => /andP [_ /eqP h1].
  apply/negP => /andP [_ /eqP h2].
  by move: hne; rewrite -h1 -h2 eqxx. }
have h := pr_bigor_indep (P := fun j => [pred q | E q && (c q == j)])
  (r := iota 0 n) mu (iota_uniq 0 n) hdis.
have e : \P_[mu] E = \P_[mu] [pred x | has [pred p | x \in
    [pred q | E q && (c q == p)]] (iota 0 n)].
{ apply: eq_pr => q.
  apply/idP/hasP => [hq|[p _ hp]].
  - exists (c q); first by rewrite mem_iota add0n leq0n /=; exact: hE.
    rewrite !inE; apply/andP; split; first exact: hq.
    exact: eqxx.
  - by move: hp; rewrite !inE => /andP [hh _]; exact: hh. }
rewrite e h.
have e2 : iota 0 n = index_iota 0 n by rewrite /index_iota subn0.
rewrite e2.
exact: big_mkord.
Qed.

Lemma ndist_point (A : choiceType) (bad : A -> bool) (mu : {distr A / R}) a :
  ndist bad mu a = if bad a then 0 else mu a.
Proof.
rewrite /ndist dletE (psum_finseq (r := [:: a])).
- by [].
- move=> a'; rewrite !inE /=.
  case hb: (bad a'); first by rewrite dnullE mulr0 eqxx.
  rewrite dunit1E; case: (a' =P a) => [->|ne].
  + by [].
  + by rewrite /= mulr0 eqxx.
- rewrite big_seq1.
  case hb: (bad a).
  + by rewrite dnullE mulr0 normr0.
  + by rewrite dunit1E eqxx mulr1 ger0_norm ?ge0_mu.
Qed.

Lemma pr_ndist (A : choiceType) (bad : A -> bool) (mu : {distr A / R})
    (E : pred A) :
  (forall q, E q -> ~~ bad q) -> \P_[ndist bad mu] E = \P_[mu] E.
Proof.
move=> hE; rewrite /pr; apply: eq_psum => q.
rewrite ndist_point.
case hq: (E q).
- by rewrite (negbTE (hE q hq)).
- by rewrite /= !mul0r.
Qed.

Lemma defer_event (A : choiceType) (bad : A -> bool) (tw : A -> A)
    (mu : {distr A / R}) :
  ndist bad mu = dmargin tw (ndist bad mu) ->
  (forall q, bad (tw q) = bad q) ->
  forall E : pred A, (forall q, E q -> ~~ bad q) ->
  \P_[mu] E = \P_[mu] [pred q | E (tw q)].
Proof.
move=> hnd hbt E hE.
rewrite -(pr_ndist _ bad mu E hE).
rewrite {1}hnd pr_dmargin.
apply: pr_ndist => q /= hq.
by rewrite -hbt; exact: hE.
Qed.

Lemma pr_supp_eq (A : choiceType) (mu : {distr A / R}) (E1 E2 : pred A) :
  (forall q, q \in dinsupp mu -> E1 q = E2 q) -> \P_[mu] E1 = \P_[mu] E2.
Proof.
move=> h; rewrite /pr; apply: eq_psum => q.
case hq: (q \in dinsupp mu).
- by rewrite (h q hq).
- by rewrite (dinsuppPn _ _ (introT idP (negbT hq))) !mulr0.
Qed.
