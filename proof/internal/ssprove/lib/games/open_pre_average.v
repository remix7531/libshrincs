(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_average

    Conditional uniformity of the hidden preimage of the candidate slot given
    the adversary view. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.defer games.fiber_perm games.uniform_seq
  games.uniform_fibre games.open_pre_defer toolkit.sample_seq.
From Shrincs Require Import games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section TargetAt.
Context (T : thf).

Lemma target_at_lt :
  forall (ts' : seq (th_T T)) (xs : seq dspr.node) j' r,
  open_pre.target_at T ts' xs j' = Some r -> (j' < size ts')%nat.
Proof.
move=> ts' xs j' r hat.
apply: contraT => hn.
have hle : (size ts' <= j')%nat by rewrite leqNgt.
have hn' : open_pre.target_at T ts' xs j' = None.
{ rewrite /open_pre.target_at nth_default //.
  rewrite size_map size_zip.
  exact: leq_trans (geq_minl _ _) hle. }
by rewrite hat in hn'.
Qed.

Lemma target_at_set_nth_same (x0 y : dspr.node) :
  forall (ts' : seq (th_T T)) (xs : seq dspr.node) j' t x,
  size ts' = size xs -> open_pre.target_at T ts' xs j' = Some (t, x) ->
  open_pre.target_at T ts' (set_nth x0 xs j' y) j' = Some (t, y).
Proof.
elim=> [|t0 ts' ih] [|x1 xs] j' t x hs hat.
- by move: hat; rewrite /open_pre.target_at /= nth_nil.
- by [].
- by [].
- case: hs => hs.
  case: j' hat => [|j'] hat.
  + move: hat; rewrite /open_pre.target_at /= => [[e1 e2]].
    by rewrite e1.
  + have := ih xs j' t x hs.
    rewrite /open_pre.target_at /= in hat *.
    by move=> /(_ hat).
Qed.

End TargetAt.

Section Average.
Context (T : thf) (encode : dspr.node -> th_M T) (ts : seq (th_T T)).

Definition view := (th_PP T * th_T T * dspr.node * th_N T)%type.

Definition vfun (s : view) : dspr.finite_node -> th_N T :=
  slot_fun T encode s.1.1.1 s.1.1.2.

Definition vrot (s : view) (x : dspr.finite_node) : dspr.finite_node :=
  fiber_next dspr.finite_node (th_N T) (vfun s) x.

Definition vfib (s : view) : seq dspr.finite_node :=
  fiber (vfun s) s.2.

(** The adversary's view of a finished run, with the hidden preimage of the
    candidate slot kept separate. *)
Definition exo (q : (nat * dspr.node) * heap) : option (view * dspr.node) :=
  match get_heap q.2 (open_pre.pp_loc T),
        open_pre.target_at T ts (get_heap q.2 open_pre.targets_loc) q.1.1 with
  | Some pp, Some (t, x) =>
      if [&& ~~ get_heap q.2 open_pre.done_loc,
             get_heap q.2 open_pre.initialized_loc,
             get_heap q.2 open_pre.revealed_loc &
             q.1.1 \notin get_heap q.2 open_pre.opened_loc]
      then Some ((pp, t, q.1.2, th_eval T pp t (encode x)), x)
      else None
  | _, _ => None
  end.

Definition twq (q : (nat * dspr.node) * heap) :=
  tw_pair (twist T encode ts q.1.1) q.

Lemma twq_cand q : (twq q).1 = q.1.
Proof. by []. Qed.

Lemma exo_twq q :
  slot_inv T ts q.2 ->
  exo (twq q) = omap (fun r => (r.1, vrot r.1 r.2)) (exo q).
Proof.
move=> [hi0 hi1].
rewrite /exo /twq /tw_pair /=.
case hpp: (get_heap q.2 (open_pre.pp_loc T)) => [pp|].
2: by rewrite /twist hpp /= hpp.
case hat: (open_pre.target_at T ts (get_heap q.2 open_pre.targets_loc) q.1.1)
  => [[t x]|].
2: by rewrite /twist hpp hat /= hpp hat.
have hin : get_heap q.2 open_pre.initialized_loc = true.
{ case hi: (get_heap q.2 open_pre.initialized_loc) => //.
  by move: hat; rewrite (hi0 hi) target_at_nil. }
have [_ hsz] := hi1 hin.
rewrite /twist hpp hat.
rewrite (get_set_heap_neq _ _ _ (open_pre.pp_loc T)) //.
rewrite (get_set_heap_neq _ _ _ open_pre.done_loc) //.
rewrite (get_set_heap_neq _ _ _ open_pre.initialized_loc) //.
rewrite (get_set_heap_neq _ _ _ open_pre.revealed_loc) //.
rewrite (get_set_heap_neq _ _ _ open_pre.opened_loc) //.
rewrite hpp get_set_heap_eq.
rewrite (target_at_set_nth_same T x _ ts _ _ t x (esym hsz) hat).
have e := fiber_next_image dspr.finite_node (th_N T)
  (slot_fun T encode pp t) x.
rewrite /slot_fun in e.
by case: ifP => //= _; rewrite /vrot /vfun /= e.
Qed.

Lemma exo_notopened q r :
  exo q = Some r -> q.1.1 \notin get_heap q.2 open_pre.opened_loc.
Proof.
rewrite /exo.
case: (get_heap q.2 (open_pre.pp_loc T)) => [pp|] //.
case: (open_pre.target_at T ts _ q.1.1) => [[t x]|] //.
by case/boolP: [&& _, _, _ & _] => // /and4P [_ _ _ h] _.
Qed.

Lemma exo_lt q r : exo q = Some r -> (q.1.1 < size ts)%nat.
Proof.
rewrite /exo.
case: (get_heap q.2 (open_pre.pp_loc T)) => [pp|] //.
case hat: (open_pre.target_at T ts _ q.1.1) => [[t x]|] //.
by move=> _; exact: target_at_lt hat.
Qed.

End Average.

Section Invariance.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)) (b : bool)
  (LA : Locations) (hsep : fseparate LA (open_pre.locations T))
  (c : raw_code ('nat × dspr.node))
  (vc : valid_code LA (open_pre.I_prefix T) c).

Definition runmu : {distr ((nat * dspr.node) * heap) / R} :=
  Pr_code (code_link c (open_pre.G_open_pre T encode target_class p ts b))
    empty_heap.

Lemma avg_invariance (E : pred ((nat * dspr.node) * heap)) :
  (forall q, E q -> isSome (exo T encode ts q)) ->
  \P_[runmu] E = \P_[runmu] [pred q | E (twq T encode ts q)].
Proof.
move=> hE.
have hlt : forall q, E q -> (q.1.1 < size ts)%nat.
{ move=> q hq; have := hE q hq.
  case hx: (exo T encode ts q) => [r|] // _.
  exact: exo_lt hx. }
have hlt' : forall q, [pred q | E (twq T encode ts q)] q -> (q.1.1 < size ts)%nat.
{ move=> q hq; have := hlt _ hq; by rewrite /twq /tw_pair /=. }
rewrite (pr_split_idx _ runmu E (fun q => q.1.1) (size ts) hlt).
rewrite (pr_split_idx _ runmu [pred q | E (twq T encode ts q)]
  (fun q => q.1.1) (size ts) hlt').
apply: eq_bigr => j _.
have hdd := open_pre_defer_run T encode target_class p ts j b LA hsep
  _ c vc.
have hnb : forall q, [pred q | E q && (q.1.1 == j)] q ->
    ~~ bad_pair (slot_bad j) q.
{ move=> q /=; case/andP => hq /eqP hj.
  have := hE q hq.
  case hx: (exo T encode ts q) => [r|] // _.
  by rewrite /bad_pair /slot_bad -hj; exact: exo_notopened hx. }
have hev := defer_event _ (bad_pair (slot_bad j))
  (tw_pair (twist T encode ts j)) runmu hdd
  (fun q => twist_bad T encode ts j q.2)
  [pred q | E q && (q.1.1 == j)] hnb.
rewrite hev.
apply: eq_pr => q /=.
rewrite !inE /=.
case hj: (q.1.1 == j).
- by rewrite /twq (eqP hj).
- by rewrite !andbF.
Qed.

Lemma runmu_inv q : q \in dinsupp runmu -> slot_inv T ts q.2.
Proof.
move=> hq.
have hinv0 : slot_inv T ts empty_heap.
{ rewrite /slot_inv !get_empty_heap; split; by []. }
exact: (defer_pres (open_pre.G_open_pre T encode target_class p ts b)
  (open_pre.I_prefix T) LA (slot_inv T ts)
  (fun h l v hl hi => adv_inv T ts LA hsep h l v hl hi)
  (fun o x ho h hi q' hq' => (prefix_ok T encode target_class p ts 0 b o x ho
    h q' hq').1 hi)
  _ c vc empty_heap hinv0 q hq).
Qed.

Definition odist1 {A : choiceType} (o : option A) : {distr A / R} :=
  match o with Some a => dunit a | None => dnull end.

Definition vnu : {distr (view T * dspr.node) / R} :=
  \dlet_(q <- runmu) odist1 (exo T encode ts q).

Lemma odist1_point (A : choiceType) (o : option A) a :
  odist1 o a = (o == Some a)%:R.
Proof.
case: o => [a'|] /=.
- by rewrite dunit1E; congr (_%:R); apply/idP/idP => [/eqP ->|/eqP [->]].
- by rewrite dnullE.
Qed.

Lemma vnu_point s x :
  vnu (s, x) = \P_[runmu] [pred q | exo T encode ts q == Some (s, x)].
Proof.
rewrite /vnu dletE /pr; apply: eq_psum => q.
by rewrite odist1_point mulrC.
Qed.

Lemma exo_fib q s x : exo T encode ts q = Some (s, x) -> x \in vfib T encode s.
Proof.
rewrite /exo.
case: (get_heap q.2 (open_pre.pp_loc T)) => [pp|] //.
case: (open_pre.target_at T ts _ q.1.1) => [[t y]|] //.
case: ifP => // _ [<- ->].
rewrite /vfib /vfun /slot_fun /=.
exact: fiber_self dspr.finite_node (th_N T) (fun z => th_eval T pp t (encode z)) _.
Qed.

Lemma vrot_inj s : injective (vrot T encode s).
Proof. exact: fiber_next_inj. Qed.

Lemma vnu_inv s x :
  vnu (s, vrot T encode s x) = vnu (s, x).
Proof.
rewrite !vnu_point.
rewrite (avg_invariance [pred q | exo T encode ts q == Some (s, vrot T encode s x)]).
- by move=> q; rewrite inE => /eqP ->.
- apply: pr_supp_eq => q hq.
  have hinv := runmu_inv q hq.
  rewrite !inE /= (exo_twq T encode ts q hinv).
  case hex: (exo T encode ts q) => [[s'' x'']|] /=.
  + apply/eqP/eqP => [[e1 e2]|[e1 e2]].
    * have hs : s'' = s by exact: e1.
      subst s''.
      have : x'' = x := vrot_inj s x'' x e2.
      by move=> ->.
    * by rewrite e1 e2.
  + by [].
Qed.

Lemma vfib_uniq s : uniq (vfib T encode s).
Proof. exact: fiber_uniq. Qed.

Lemma vfib_cl s (x : dspr.finite_node) :
  x \in vfib T encode s -> vrot T encode s x \in vfib T encode s.
Proof.
rewrite /vfib !mem_fiber => /eqP hx.
by rewrite /vrot (fiber_next_image dspr.finite_node (th_N T) (vfun T encode s) x) hx.
Qed.

Lemma vfib_cyc s (x1 x2 : dspr.finite_node) :
  x1 \in vfib T encode s -> x2 \in vfib T encode s ->
  exists k, iter k (vrot T encode s) x1 = x2.
Proof.
rewrite /vfib !mem_fiber => /eqP h1 h2.
have : x2 \in fiber (vfun T encode s) (vfun T encode s x1).
{ by rewrite mem_fiber h1; exact: h2. }
exact: fiber_next_reach.
Qed.

Lemma vnu_supp s x : vnu (s, x) != 0 -> x \in vfib T encode s.
Proof.
rewrite vnu_point => hne.
apply: contraTT hne => hx.
rewrite negbK.
suff -> : \P_[runmu] [pred q | exo T encode ts q == Some (s, x)] = 0 by [].
apply: eq0_pr => q _.
rewrite inE; apply/negP => /eqP hq.
by move: hx; rewrite (exo_fib q s x hq).
Qed.

Lemma vnu_uniform :
  vnu = \dlet_(s <- dmargin fst vnu)
    \dlet_(x <- (drat (vfib T encode s) : {distr dspr.node / R})) dunit (s, x).
Proof.
exact: (uniform_fibre (view T) dspr.node (vrot T encode) (vfib T encode) vnu
  vfib_uniq vnu_supp vfib_cl vfib_cyc (fun s x _ => vnu_inv s x)).
Qed.

Definition exo_event (Psi : view T -> dspr.node -> bool)
    (q : (nat * dspr.node) * heap) : bool :=
  match exo T encode ts q with Some r => Psi r.1 r.2 | None => false end.

Lemma pr_exo (Psi : view T -> dspr.node -> bool) :
  \P_[runmu] (exo_event Psi) =
  (\dlet_(s <- dmargin fst vnu)
    \dlet_(x <- (drat (vfib T encode s) : {distr dspr.node / R}))
      dunit (Psi s x)) true.
Proof.
have e1 : (\dlet_(r <- vnu) dunit (Psi r.1 r.2) : {distr bool / R}) true =
    \P_[runmu] (exo_event Psi).
{ rewrite /vnu dlet_dlet_ext dletE /pr; apply: eq_psum => q.
  rewrite mulrC; congr (_ * _).
  rewrite /exo_event.
  case: (exo T encode ts q) => [r|] /=.
  - by rewrite dlet_unit_ext dunit1E eqb_id.
  - by rewrite dlet_null_ext dnullE. }
rewrite -e1.
have e2 : (\dlet_(r <- vnu) dunit (Psi r.1 r.2) : {distr bool / R}) =
  \dlet_(s <- dmargin fst vnu)
    \dlet_(x <- (drat (vfib T encode s) : {distr dspr.node / R}))
      dunit (Psi s x).
{ rewrite {1}vnu_uniform dlet_dlet_ext.
  apply: eq_dlet => s.
  rewrite dlet_dlet_ext.
  apply: eq_dlet => x.
  by rewrite dlet_unit_ext. }
by rewrite e2.
Qed.

Lemma pr_exo_marg (Psi : view T -> bool) :
  \P_[runmu] (exo_event (fun s _ => Psi s)) =
  (\dlet_(s <- dmargin fst vnu) dunit (Psi s)) true.
Proof.
have e1 : (\dlet_(r <- vnu) dunit (Psi r.1) : {distr bool / R}) true =
    \P_[runmu] (exo_event (fun s _ => Psi s)).
{ rewrite /vnu dlet_dlet_ext dletE /pr; apply: eq_psum => q.
  rewrite mulrC; congr (_ * _).
  rewrite /exo_event.
  case: (exo T encode ts q) => [r|] /=.
  - by rewrite dlet_unit_ext dunit1E eqb_id.
  - by rewrite dlet_null_ext dnullE. }
rewrite -e1.
by rewrite dlet_dmargin_ext.
Qed.

End Invariance.
