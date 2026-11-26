(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre

    The finite-fiber OpenPRE argument retains the signed DSPR baseline.
    These conditional distributions expose the resampling calculation that
    must be coupled to the transcript of a static opening reduction. *)

From Shrincs.internal.ssprove.lib Require Import
  prelude games.dspr games.canonical toolkit.sample_seq toolkit.batch_map.
From mathcomp Require Import reals distr realsum.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Section Fibers.
Context (X : finType) (Y : eqType) (f : X -> Y).

Definition fiber_size (y : Y) := #|[pred x | f x == y]|.

Lemma fiber_size_positive x : (0 < fiber_size (f x))%nat.
Proof. apply/card_gt0P. exists x. by rewrite inE eqxx. Qed.

Lemma fiber_size_second x :
  dspr.second_preimage f x = (1 < fiber_size (f x))%nat.
Proof.
rewrite /fiber_size (cardD1 x) inE eqxx /=.
apply/idP/idP.
- move/existsP=> [z /andP[hz hf]].
  apply/card_gt0P.
  exists z.
  by rewrite !inE hz hf.
- move/card_gt0P=> [z hz].
  apply/existsP.
  exists z.
  by move: hz; rewrite !inE.
Qed.

Lemma fiber_second_constant x z : f x = f z ->
  dspr.second_preimage f x = dspr.second_preimage f z.
Proof. by move=> he; rewrite !fiber_size_second he. Qed.

(** The candidate's opening status forces the always-true guess for opened
    positions. Otherwise the reduction guesses whether the hidden preimage
    differs from the candidate. *)
Definition fiber_guess (x m : X) (opened : bool) := ((x != m) || opened)%bool.

Definition fiber_dspr (b : bool) (y : Y) (m : X) (opened : bool) : R :=
  (\sum_(x : X | f x == y)
    (if b then dspr.second_preimage f x == fiber_guess x m opened
     else dspr.second_preimage f x)%:R) / (fiber_size y)%:R.

Definition fiber_tcr (y : Y) (m : X) (opened : bool) : R :=
  (\sum_(x : X | f x == y)
    ((~~ opened) && (x != m) && (f m == y))%:R) / (fiber_size y)%:R.

Definition fiber_open_pre (y : Y) (m : X) (opened : bool) : R :=
  ((~~ opened) && (f m == y))%:R.

Lemma dspr_guess_signed sp different opened :
  (sp == ((different || opened)%bool))%:R - sp%:R =
    (if (different || opened)%bool then 0 else if sp then -1 else 1) :> R.
Proof. by case: sp; case: different; case: opened; rewrite /= ?subrr ?subr0 ?sub0r. Qed.

Lemma fiber_dspr_signed y m opened :
  fiber_dspr true y m opened - fiber_dspr false y m opened =
    (if (opened || (f m != y))%bool then 0
     else if dspr.second_preimage f m then -1 else 1) /
      (fiber_size y)%:R.
Proof.
rewrite /fiber_dspr -mulrBl -sumrB.
under eq_bigr do rewrite /fiber_guess dspr_guess_signed.
case ho: opened.
- rewrite /=.
  rewrite big1 ?mul0r // => x _.
  by rewrite orbT.
- rewrite /=.
  case hm: (f m == y).
  + rewrite /= (bigD1 m hm) eqxx /=.
    rewrite big1 ?addr0 // => x /andP[_ hx].
    by rewrite hx.
  + rewrite /= big1 ?mul0r // => x hx.
    have hxm : x != m by apply/eqP=> he; subst x; rewrite hm in hx.
    by rewrite hxm.
Qed.

Lemma fiber_tcr_count y m opened :
  fiber_tcr y m opened =
    if (opened || (f m != y))%bool then 0
    else ((fiber_size y)%:R - 1) / (fiber_size y)%:R.
Proof.
rewrite /fiber_tcr.
case ho: opened.
- by rewrite /= big1 ?mul0r //.
- case hm: (f m == y).
  + rewrite /=.
    have he : (\sum_(x : X | f x == y) (x != m)%:R : R) =
        (fiber_size y)%:R - 1.
    { rewrite /fiber_size (cardD1 m) inE hm /= natrD /=.
      rewrite addrC addKr.
      rewrite -natr_sum.
      congr (_%:R).
      rewrite -sum1_card.
      rewrite big_mkcond [RHS]big_mkcond.
      apply: eq_bigr => x _.
      rewrite !inE.
      by case: (f x == y); case: (x == m). }
    under eq_bigr do rewrite andbT.
    by rewrite he.
  + rewrite /= big1 ?mul0r // => x _.
    by rewrite andbF.
Qed.

(** One conditional OpenPRE success is paid by the signed decision gap
    and three target-collision successes. The second-preimage baseline is
    subtracted exactly once. *)
Lemma fiber_open_pre_signed y m opened :
  fiber_open_pre y m opened <=
    fiber_dspr true y m opened - fiber_dspr false y m opened +
      3 * fiber_tcr y m opened.
Proof.
rewrite /fiber_open_pre fiber_dspr_signed fiber_tcr_count.
case: opened => /=; first by rewrite mul0r mulr0 addr0.
case hm: (f m == y) => /=; last by rewrite mul0r mulr0 addr0.
move/eqP: hm => <-.
rewrite fiber_size_second.
have hp := fiber_size_positive m.
case hs: (1 < fiber_size (f m))%nat.
- (* A nonsingleton fiber has at least two elements. *)
  have hn : 0 < (fiber_size (f m))%:R :> R by rewrite ltr0n.
  have htwo : 2 <= (fiber_size (f m))%:R :> R by rewrite ler_nat.
  rewrite mulrA -mulrDl ler_pdivlMr // mul1r.
  rewrite -subr_ge0.
  have he : -1 + 3 * ((fiber_size (f m))%:R - 1) -
      (fiber_size (f m))%:R = 2 * ((fiber_size (f m))%:R - 2) :> R by ring.
  rewrite he mulr_ge0 ?ler0n // subr_ge0.
  exact: htwo.
- (* A nonempty fiber without a second preimage is a singleton. *)
  have he : fiber_size (f m) = 1%nat.
  { apply/eqP; rewrite eqn_leq; apply/andP; split; last exact: hp.
    by rewrite leqNgt hs. }
  by rewrite he /= invr1 mulr1 subrr mul0r mulr0 addr0.
Qed.

Lemma fiber_open_pre_positive_gap y m opened :
  fiber_open_pre y m opened <=
    Num.max 0 (fiber_dspr true y m opened - fiber_dspr false y m opened) +
      3 * fiber_tcr y m opened.
Proof.
eapply le_trans; first exact: fiber_open_pre_signed.
apply: lerD; last exact: lexx.
by rewrite Order.TotalTheory.le_max lexx orbT.
Qed.

Lemma fiber_uniform_point y x :
  (drat (fiber f y) : {distr X / R}) x =
    (f x == y)%:R / (fiber_size y)%:R.
Proof.
rewrite drat1E (count_uniq_mem _ (fiber_uniq X Y f y)) mem_fiber.
by rewrite /fiber enumT /fiber_size cardE.
Qed.

Lemma fiber_uniform_probability y (test : X -> bool) :
  (\dlet_(x <- (drat (fiber f y) : {distr X / R})) dunit (test x)) true =
    (\sum_(x : X | f x == y) (test x)%:R) / (fiber_size y)%:R.
Proof.
rewrite dletE psum_fin.
under eq_bigr do rewrite ger0_norm ?mulr_ge0 ?ge0_mu //.
under eq_bigr do rewrite fiber_uniform_point dunit1E eqb_id.
rewrite [in RHS]big_mkcond mulr_suml.
apply: eq_bigr => x _.
case: (f x == y) => /=.
- by rewrite mul1r mulrC.
- by rewrite !mul0r.
Qed.

Definition decision_measure (b : bool) y m opened : {distr bool / R} :=
  \dlet_(x <- (drat (fiber f y) : {distr X / R}))
    dunit (if b then dspr.second_preimage f x == fiber_guess x m opened
           else dspr.second_preimage f x).

(** Conditional analogue of the real-side simulation inequality. *)
Lemma dspr_true_le y m opened :
  fiber_dspr true y m opened <= decision_measure true y m opened true.
Proof.
by rewrite /decision_measure fiber_uniform_probability.
Qed.

(** The baseline is preserved exactly, including fibers on which guessing
    incorrectly makes the signed difference negative. *)
Lemma dspr_perfect_false y m opened :
  fiber_dspr false y m opened = decision_measure false y m opened true.
Proof.
by rewrite /decision_measure fiber_uniform_probability.
Qed.

Lemma open_pre_signed_gap y m opened :
  fiber_open_pre y m opened <=
    Num.max 0 (decision_measure true y m opened true -
      decision_measure false y m opened true) + 3 * fiber_tcr y m opened.
Proof.
rewrite /decision_measure !fiber_uniform_probability.
exact: fiber_open_pre_positive_gap.
Qed.

(** The complete finite transcript average keeps negative slices until
    after summation. Clipping each slice would be a different advantage. *)
Lemma fiber_open_pre_average (S : finType) (mu : {distr S / R})
    (output : S -> Y) (candidate : S -> X) (opened : S -> bool) :
  \sum_(s : S) mu s * fiber_open_pre (output s) (candidate s) (opened s) <=
    Num.max 0
      ((\sum_(s : S) mu s * fiber_dspr true (output s) (candidate s) (opened s)) -
       (\sum_(s : S) mu s * fiber_dspr false (output s) (candidate s) (opened s))) +
    3 * (\sum_(s : S) mu s * fiber_tcr (output s) (candidate s) (opened s)).
Proof.
have h : \sum_(s : S) mu s * fiber_open_pre (output s) (candidate s) (opened s) <=
    \sum_(s : S) mu s *
      (fiber_dspr true (output s) (candidate s) (opened s) -
       fiber_dspr false (output s) (candidate s) (opened s) +
       3 * fiber_tcr (output s) (candidate s) (opened s)).
{ apply: ler_sum => s _.
  apply: ler_wpM2l; first exact: ge0_mu.
  exact: fiber_open_pre_signed. }
eapply le_trans; first exact: h.
under eq_bigr do rewrite mulrDr mulrBr.
rewrite big_split /= sumrB.
apply: lerD.
- by rewrite Order.TotalTheory.le_max lexx orbT.
- rewrite mulr_sumr.
  apply: ler_sum => s _.
  have -> : mu s * (3 * fiber_tcr (output s) (candidate s) (opened s)) =
      3 * (mu s * fiber_tcr (output s) (candidate s) (opened s)) by ring.
  exact: lexx.
Qed.

End Fibers.

Section Resampling.
Context (X : finType) (Y : choiceType) (f : X -> Y).

Lemma uniform_finite_point x :
  (drat (enum X) : {distr X / R}) x = (#|X|)%:R^-1.
Proof.
rewrite drat1E (count_uniq_mem _ (enum_uniq X)) mem_enum.
by rewrite inE /= -cardE div1r.
Qed.

Lemma uniform_image_point y :
  dmargin f (drat (enum X) : {distr X / R}) y =
    (fiber_size X Y f y)%:R / (#|X|)%:R.
Proof.
rewrite dmarginE dletE psum_fin.
under eq_bigr do rewrite ger0_norm ?mulr_ge0 ?ge0_mu //
  uniform_finite_point dunit1E.
transitivity (\sum_(x : X | f x == y) (#|X|)%:R^-1 : R).
- rewrite [in RHS]big_mkcond.
  apply: eq_bigr => x _.
  by case: (f x == y); rewrite /= ?mulr1 ?mulr0.
- by rewrite big_const iter_addr addr0 -mulr_natr mulrC /fiber_size.
Qed.

(** A uniform input can be sampled by first sampling its image, then a
    uniform member of that image's fiber. Both samplers retain the joint law. *)
Lemma fiber_resample_joint :
  (\dlet_(x <- (drat (enum X) : {distr X / R})) dunit (f x, x)) =
    (\dlet_(y <- dmargin f (drat (enum X) : {distr X / R}))
      \dlet_(x <- (drat (fiber f y) : {distr X / R})) dunit (y, x)).
Proof.
have hp (d : {distr X / R}) (a y : Y) (x : X) :
    (\dlet_(z <- d) dunit (a, z)) (y, x) = (a == y)%:R * d x.
{ case: (a =P y) => [<-|hne].
  - rewrite mul1r -dmarginE.
    apply: byte_sampling.dmargin_inj_at.
    by move=> u v [].
  - rewrite mul0r.
    apply: dlet_eq0 => z _.
    apply/eqP => [[he _]].
    exact: hne he. }
apply distr_ext => [[y x]].
rewrite dletE psum_fin (bigD1 x) //=.
rewrite big1.
- move=> z hz.
  by rewrite dunit1E xpair_eqE (negbTE hz) andbF mulr0 normr0.
- rewrite addr0 ger0_norm ?mulr_ge0 ?ge0_mu //
    dunit1E xpair_eqE eqxx andbT.
  rewrite [in RHS]dletE (psum_finseq (r := [:: y])).
  + by [].
  + move=> z /=; rewrite !inE => hz.
    case he: (z == y) => //.
    by move: hz; rewrite hp he mul0r mulr0 eqxx.
  + rewrite big_seq1 hp eqxx mul1r ger0_norm ?mulr_ge0 ?ge0_mu //
      uniform_finite_point uniform_image_point fiber_uniform_point.
    case: (f x =P y) => [<-|hne].
    * have hd : (fiber_size X Y f (f x))%:R != 0 :> R.
      { by rewrite pnatr_eq0 -lt0n fiber_size_positive. }
      by rewrite mulr1 mul1r mulrAC divff // mul1r.
    * by rewrite mulr0 mul0r mulr0.
Qed.

End Resampling.

Section Averaging.
Context (X : finType) (Y : eqType) (f : X -> Y).

Definition collision_measure y m opened : {distr bool / R} :=
  \dlet_(x <- (drat (fiber f y) : {distr X / R}))
    dunit ((~~ opened) && (x != m) && (f m == y)).

Lemma collision_measure_probability y m opened :
  collision_measure y m opened true = fiber_tcr X Y f y m opened.
Proof.
by rewrite /collision_measure fiber_uniform_probability.
Qed.

(** Negative decision slices are retained until after the entire transcript
    has been averaged. The transcript type need not be finite. *)
Lemma open_pre_countable (S : choiceType) (mu : {distr S / R})
    (output : S -> Y) (candidate : S -> X) (opened : S -> bool) :
  (\dlet_(s <- mu) dunit ((~~ opened s) && (f (candidate s) == output s))) true <=
    Num.max 0
      ((\dlet_(s <- mu)
          decision_measure X Y f true (output s) (candidate s) (opened s)) true -
       (\dlet_(s <- mu)
          decision_measure X Y f false (output s) (candidate s) (opened s)) true) +
    3 * (\dlet_(s <- mu)
      collision_measure (output s) (candidate s) (opened s)) true.
Proof.
pose u s := (dunit ((~~ opened s) && (f (candidate s) == output s))
  : {distr bool / R}).
pose d b s := decision_measure X Y f b (output s) (candidate s) (opened s).
pose c s := collision_measure (output s) (candidate s) (opened s).
have hs s : u s true + d false s true <= d true s true + 3 * c s true.
{ rewrite /u /d /c dunit1E eqb_id.
  rewrite collision_measure_probability /decision_measure
    !fiber_uniform_probability.
  have h := fiber_open_pre_signed X Y f (output s) (candidate s) (opened s).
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

End Averaging.

Definition mixture_three (mu : 'I_3 -> {distr bool / R}) : {distr bool / R} :=
  \dlet_(i <- (uniform 3).π2) mu i.

Lemma mixture_three_probability mu :
  mixture_three mu true = (\sum_(i < 3) mu i true) / 3.
Proof.
by rewrite /mixture_three dlet_uniform.
Qed.

(** Cancellation is excluded by nonnegative component gaps. Canonical
    terminal search checks satisfy this condition through ideal success zero. *)
Lemma mixture_three_nonnegative (mu nu : 'I_3 -> {distr bool / R}) :
  (forall i, nu i true <= mu i true) ->
  \sum_(i < 3) `|mu i true - nu i true| =
    3 * `|mixture_three mu true - mixture_three nu true|.
Proof.
move=> hn.
have hdiff i : 0 <= mu i true - nu i true by rewrite subr_ge0 hn.
have hs : 0 <= \sum_(i < 3) (mu i true - nu i true).
{ apply: sumr_ge0 => i _.
  exact: hdiff. }
under eq_bigr do rewrite ger0_norm ?hdiff //.
rewrite !mixture_three_probability -mulrBl -sumrB.
rewrite ger0_norm ?mulr_ge0 ?invr_ge0 ?ler0n //.
rewrite mulrCA mulfV ?mulr1.
- by rewrite pnatr_eq0.
- by [].
Qed.

(* ------------------------------------------------------------------ *)
(** ** Static commitment and opening protocol *)

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module open_pre.

Definition node_sampler : dist dspr.node.
Proof.
notypeclasses refine {code
  x ← sample (existT _ dspr.node
    (drat (enum dspr.finite_node) : {distr dspr.node / R})) ;; ret x
}.
ssprove_valid.
Defined.

Section Protocol.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)).

Definition OQUERY : nat := 3220.
Definition OREVEAL : nat := 3221.
Definition OOPEN : nat := 3222.
Definition OCHECK : nat := 3223.
Definition ORUN : nat := 3224.
Definition pp_loc := mkloc 3230 (None : option (th_PP T)).
Definition initialized_loc := mkloc 3231 false.
Definition targets_loc := mkloc 3232 ([::] : seq dspr.node).
Definition opened_loc := mkloc 3233 ([::] : seq nat).
Definition revealed_loc := mkloc 3234 false.
Definition done_loc := mkloc 3235 false.
Definition locations :=
  [fmap pp_loc; initialized_loc; targets_loc; opened_loc; revealed_loc; done_loc].

Definition I_prefix := [interface
  [ OQUERY ] : { 'unit ~> 'list (th_N T) };
  [ OREVEAL ] : { 'unit ~> th_PP T };
  [ OOPEN ] : { 'nat ~> dspr.node };
  [ EVAL ] : { th_T T × th_M T ~> th_N T }
].
Definition I_open_pre := [interface
  [ OQUERY ] : { 'unit ~> 'list (th_N T) };
  [ OREVEAL ] : { 'unit ~> th_PP T };
  [ OOPEN ] : { 'nat ~> dspr.node };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ OCHECK ] : { 'nat × dspr.node ~> 'bool }
].

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get pp_loc ;;
  match ppo with
  | Some pp => ret pp
  | None => pp ← th_dPP T ;; #put pp_loc := Some pp ;; ret pp
  end.

#[export] Instance get_pp_valid I : ValidCode locations I get_pp.
Proof. rewrite /get_pp /locations. ssprove_valid. Qed.

Definition target_at (xs : seq dspr.node) (j : nat) :=
  nth None [seq Some tx | tx <- zip ts xs] j.

(** All reads, initialization, reveal, terminal and unopened-slot checks
    precede the bit. An absent target returns false in both branches. *)
Definition check_body (b : bool) (candidate : nat * dspr.node) : raw_code 'bool :=
  done ← get done_loc ;; #assert ~~ done ;;
  initialized ← get initialized_loc ;; #assert initialized ;;
  revealed ← get revealed_loc ;; #assert revealed ;;
  pp ← getSome pp_loc ;;
  xs ← get targets_loc ;;
  opened ← get opened_loc ;;
  #assert candidate.1 \notin opened ;;
  #put done_loc := true ;;
  match target_at xs candidate.1 with
  | None => ret false
  | Some (t, x) =>
      ret (b && (th_eval T pp t (encode candidate.2) == th_eval T pp t (encode x)))
  end.

#[export] Instance check_valid I b candidate :
  ValidCode locations I (check_body b candidate).
Proof. rewrite /check_body /locations. ssprove_valid. Qed.

(** The schedule is fixed before the seed is sampled. QUERY commits every
    slot exactly once, REVEAL closes commitment, and OPEN returns only stored
    inputs. Evaluation excludes the complete static target class. *)
Definition G_open_pre (b : bool) : game I_open_pre :=
  [package locations;
    [ OQUERY ] : { 'unit ~> 'list (th_N T) } (_) {
      done ← get done_loc ;; #assert ~~ done ;;
      initialized ← get initialized_loc ;; #assert ~~ initialized ;;
      revealed ← get revealed_loc ;; #assert ~~ revealed ;;
      #assert (size ts <= p)%nat ;;
      #assert uniq ts ;;
      #assert all target_class ts ;;
      pp ← get_pp ;;
      xs ← sample_seq node_sampler (size ts) ;;
      #put targets_loc := xs ;;
      #put initialized_loc := true ;;
      ret [seq th_eval T pp tx.1 (encode tx.2) | tx <- zip ts xs]
    };
    [ OREVEAL ] : { 'unit ~> th_PP T } (_) {
      done ← get done_loc ;; #assert ~~ done ;;
      initialized ← get initialized_loc ;; #assert initialized ;;
      pp ← getSome pp_loc ;;
      #put revealed_loc := true ;;
      ret pp
    };
    [ OOPEN ] : { 'nat ~> dspr.node } (j) {
      done ← get done_loc ;; #assert ~~ done ;;
      initialized ← get initialized_loc ;; #assert initialized ;;
      revealed ← get revealed_loc ;; #assert revealed ;;
      xs ← get targets_loc ;;
      match target_at xs j with
      | None => fail
      | Some (_, x) =>
          opened ← get opened_loc ;;
          #put opened_loc := rcons opened j ;;
          ret x
      end
    };
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      done ← get done_loc ;; #assert ~~ done ;;
      #assert ~~ target_class t ;;
      pp ← get_pp ;; ret (th_eval T pp t m)
    };
    [ OCHECK ] : { 'nat × dspr.node ~> 'bool } (candidate) {
      check_body b candidate
    }
  ].

Lemma check_false candidate h :
  dfst (Pr_code (check_body false candidate) h) true = 0.
Proof.
have hz : dfst (dnull : {distr (bool * heap) / R}) true = 0.
{ by rewrite dmarginE dlet_null_ext dnullE. }
rewrite /check_body Pr_code_get.
case: (get_heap h done_loc).
- by rewrite /= Pr_code_sample dlet_null_ext hz.
- rewrite /= Pr_code_get.
  case: (get_heap h initialized_loc).
  2: by rewrite /= Pr_code_sample dlet_null_ext hz.
  rewrite /= Pr_code_get.
  case: (get_heap h revealed_loc).
  2: by rewrite /= Pr_code_sample dlet_null_ext hz.
  rewrite /= Pr_code_get.
  case: (get_heap h pp_loc) => [pp|].
  2: by rewrite /= Pr_code_sample dlet_null_ext hz.
  rewrite /= !Pr_code_get.
  case: (candidate.1 \notin get_heap h opened_loc).
  2: by rewrite /= Pr_code_sample dlet_null_ext hz.
  rewrite /= Pr_code_put.
  case: (target_at _ _) => [[t x]|];
    by rewrite Pr_code_ret (dmargin_dunit (_, _) fst) dunit1E.
Qed.

Lemma prefix_sub : fsubmap I_prefix I_open_pre.
Proof. apply fhas_fsubmap => kv hkv. fmap_invert hkv; by fmap_solve. Qed.

Definition canonical_forger (LA : Locations)
    (c : raw_code ('nat × dspr.node)) (vc : ValidCode LA I_prefix c) :
    package I_open_pre A_export.
Proof.
notypeclasses refine [package LA;
  [ RUN.1 ] : { 'unit ~> 'bool } (_) {
    candidate ← c ;;
    call [ OCHECK ] : { 'nat × dspr.node ~> 'bool } candidate
  }
].
ssprove_valid.
eapply valid_injectMap; last exact: vc.
exact: prefix_sub.
Defined.

Lemma canonical_terminal LA c vc :
  terminal_adversary ('nat × dspr.node) OCHECK (canonical_forger LA c vc).
Proof.
exists c.
by rewrite /canonical_forger /terminal_measure /resolve /= coerce_kleisliE.
Qed.

Lemma canonical_ideal_zero LA c vc :
  Pr' (canonical_forger LA c vc ∘ G_open_pre false)%sep true = 0.
Proof.
apply: (terminal_adversary_zero ('nat × dspr.node) OCHECK _ _
  (canonical_terminal LA c vc)).
move=> candidate h.
have he : resolve (G_open_pre false) (mkopsig OCHECK ('nat × dspr.node) 'bool)
    candidate = check_body false candidate by simplify_linking.
rewrite he.
exact: check_false.
Qed.

Lemma canonical_advantage LA c vc :
  AdvOf G_open_pre (canonical_forger LA c vc) =
    Pr' (canonical_forger LA c vc ∘ G_open_pre true)%sep true.
Proof.
by rewrite AdvE canonical_ideal_zero subr0 ger0_norm.
Qed.

End Protocol.
End open_pre.

(* ------------------------------------------------------------------ *)
(** ** Constructed three-way adversaries *)

Section ThreeAdversaries.
Context (LA : Locations) (I : Interface) (c : 'I_3 -> raw_code 'bool)
  (vc : forall i, ValidCode LA I (c i)).

Definition component_adversary (i : 'I_3) : package I A_export.
Proof.
notypeclasses refine [package LA;
  [ RUN.1 ] : { 'unit ~> 'bool } (_) { c i }
].
ssprove_valid; exact: vc.
Defined.

Definition mixed_adversary : package I A_export.
Proof.
notypeclasses refine [package LA;
  [ RUN.1 ] : { 'unit ~> 'bool } (_) { i ← sample uniform 3 ;; c i }
].
ssprove_valid; exact: vc.
Defined.

Lemma mixed_probability (G : nom_package) :
  Pr' (mixed_adversary ∘ G)%sep true =
    (\sum_(i < 3) Pr' (component_adversary i ∘ G)%sep true) / 3.
Proof.
pose pi := fresh G (mixed_adversary : nom_package).
have hd : disj (pi ∙ (mixed_adversary : nom_package)) G
  by rewrite disjC; exact: fresh_disjoint.
have hdi i : disj (pi ∙ (component_adversary i : nom_package)) G
  by exact: hd.
rewrite -{1}(@rename_alpha _ (mixed_adversary : nom_package) pi).
rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link.
rewrite -rename_resolve /mixed_adversary /resolve /= coerce_kleisliE.
cbn [rename rename_code_def code_link].
rewrite Pr_code_sample dfst_dlet_commut dlet_uniform.
congr (_ / _).
apply: eq_bigr => i _.
rewrite -{1}(@rename_alpha _ (component_adversary i : nom_package) pi).
rewrite /Pr' -(link_sep_link (hdi i)) Pr_Pr_code resolve_link.
by rewrite -rename_resolve /component_adversary /resolve /= coerce_kleisliE.
Qed.

(** Component gaps cannot cancel when each canonical ideal endpoint has zero
    success. The identity is for the constructed package, including separation. *)
Lemma mixed_advantage_nonnegative (G : bool -> nom_package) :
  (forall i, Pr' (component_adversary i ∘ G false)%sep true <=
    Pr' (component_adversary i ∘ G true)%sep true) ->
  \sum_(i < 3) AdvOf G (component_adversary i) =
    3 * AdvOf G mixed_adversary.
Proof.
move=> hn.
under eq_bigr do rewrite AdvE.
rewrite [in RHS]AdvE.
have ht := mixed_probability (G true).
have hf := mixed_probability (G false).
have hm := mixture_three_nonnegative
  (fun i => Pr' (component_adversary i ∘ G true)%sep)
  (fun i => Pr' (component_adversary i ∘ G false)%sep) hn.
have hmt := mixture_three_probability
  (fun i => Pr' (component_adversary i ∘ G true)%sep).
have hmf := mixture_three_probability
  (fun i => Pr' (component_adversary i ∘ G false)%sep).
have et := eq_trans hmt (esym ht).
have ef := eq_trans hmf (esym hf).
have he := congr2 (fun a b : R => 3 * `|a - b|) et ef.
exact: eq_trans hm he.
Qed.

Lemma mixed_advantage_ideal_zero (G : bool -> nom_package) :
  (forall i, Pr' (component_adversary i ∘ G false)%sep true = 0) ->
  \sum_(i < 3) AdvOf G (component_adversary i) =
    3 * AdvOf G mixed_adversary.
Proof.
move=> hz.
apply: mixed_advantage_nonnegative => i.
have hi := ge0_mu (Pr' (component_adversary i ∘ G true)%sep) true.
exact: (@eq_ind_r R 0
  (fun z : R => is_true (z <= Pr' (component_adversary i ∘ G true)%sep true))
  hi _ (hz i)).
Qed.

End ThreeAdversaries.

Lemma smtcr_terminal_ideal_zero (T : thf) (target_class : th_T T -> bool)
    (p : nat) (A : nom_package) :
  terminal_adversary ('nat × th_M T) smtcr.CHECK A ->
  Pr' (A ∘ smtcr.SMTCR_game T target_class p false)%sep true = 0.
Proof.
move=> ht.
apply: (terminal_adversary_zero ('nat × th_M T) smtcr.CHECK _ _ ht).
move=> [j m] h.
simplify_linking.
rewrite Pr_code_get.
case: (get_heap h smtcr.tcr_rev_loc).
- by rewrite /= Pr_code_ret (dmargin_dunit (_, _) fst) dunit1E.
- by rewrite /= Pr_code_sample dlet_null_ext dmarginE dlet_null_ext dnullE.
Qed.

(** In the canonical SM-TCR setting no numerical nonnegativity premise is
    needed: the actual ideal checks give zero success for every component. *)
Lemma mixed_smtcr_advantage (T : thf) (target_class : th_T T -> bool)
    (p : nat) (LA : Locations) (c : 'I_3 -> raw_code 'bool)
    (vc : forall i, ValidCode LA (smtcr.I_SMTCR T) (c i)) :
  (forall i, terminal_adversary ('nat × th_M T) smtcr.CHECK
    (component_adversary LA (smtcr.I_SMTCR T) c vc i)) ->
  \sum_(i < 3) AdvOf (smtcr.SMTCR_game T target_class p)
    (component_adversary LA (smtcr.I_SMTCR T) c vc i) =
  3 * AdvOf (smtcr.SMTCR_game T target_class p)
    (mixed_adversary LA (smtcr.I_SMTCR T) c vc).
Proof.
move=> ht.
apply: (mixed_advantage_ideal_zero LA (smtcr.I_SMTCR T) c vc
  (fun b => smtcr.SMTCR_game T target_class p b)) => i.
exact: (smtcr_terminal_ideal_zero T target_class p _ (ht i)).
Qed.

Module open_pre_dspr.
Section Capture.
Context (T : thf) (target_class : th_T T -> bool) (p : nat)
  (ts : seq (th_T T)).

Definition OCAPTURE : nat := 3225.
Definition I_capture := [interface
  [ open_pre.OQUERY ] : { 'unit ~> 'list (th_N T) };
  [ open_pre.OREVEAL ] : { 'unit ~> th_PP T };
  [ open_pre.OOPEN ] : { 'nat ~> dspr.node };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ OCAPTURE ] : { 'nat × dspr.node ~> 'nat × 'bool }
].

Definition query_targets (txs : seq (th_T T * dspr.node)) :=
  query_list (fun tx =>
    call [ dspr.DQUERY ] : { th_T T × dspr.node ~> th_N T } tx) txs.

Lemma query_targets_valid (L : Locations) txs :
  ValidCode L (dspr.I_DSPR_prefix T) (query_targets txs).
Proof.
rewrite /query_targets.
elim: txs => [|tx txs ih] /=; ssprove_valid.
Qed.

(** Candidate-producing simulation package. Its validity is independent of
    the later adaptive resampling and game-coupling obligations. *)
Definition R_capture : package (dspr.I_DSPR_prefix T) I_capture.
Proof.
notypeclasses refine [package (open_pre.locations T);
  [ open_pre.OQUERY ] : { 'unit ~> 'list (th_N T) } (_) {
    done ← get open_pre.done_loc ;; #assert ~~ done ;;
    initialized ← get open_pre.initialized_loc ;; #assert ~~ initialized ;;
    revealed ← get open_pre.revealed_loc ;; #assert ~~ revealed ;;
    #assert (size ts <= p)%nat ;;
    #assert uniq ts ;;
    #assert all target_class ts ;;
    xs ← sample_seq open_pre.node_sampler (size ts) ;;
    ys ← query_targets (zip ts xs) ;;
    #put open_pre.targets_loc := xs ;;
    #put open_pre.initialized_loc := true ;;
    ret ys
  };
  [ open_pre.OREVEAL ] : { 'unit ~> th_PP T } (_) {
    done ← get open_pre.done_loc ;; #assert ~~ done ;;
    initialized ← get open_pre.initialized_loc ;; #assert initialized ;;
    pp ← call [ dspr.DGETPP ] : { 'unit ~> th_PP T } tt ;;
    #put (open_pre.pp_loc T) := Some pp ;;
    #put open_pre.revealed_loc := true ;;
    ret pp
  };
  [ open_pre.OOPEN ] : { 'nat ~> dspr.node } (j) {
    done ← get open_pre.done_loc ;; #assert ~~ done ;;
    initialized ← get open_pre.initialized_loc ;; #assert initialized ;;
    revealed ← get open_pre.revealed_loc ;; #assert revealed ;;
    xs ← get open_pre.targets_loc ;;
    match open_pre.target_at T ts xs j with
    | None => fail
    | Some (_, x) =>
        opened ← get open_pre.opened_loc ;;
        #put open_pre.opened_loc := rcons opened j ;;
        ret x
    end
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } (x) {
    done ← get open_pre.done_loc ;; #assert ~~ done ;;
    call [ EVAL ] : { th_T T × th_M T ~> th_N T } x
  };
  [ OCAPTURE ] : { 'nat × dspr.node ~> 'nat × 'bool } (candidate) {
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
    end
  }
].
ssprove_valid; try exact: query_targets_valid.
exact: sample_seq_valid.
Defined.

Lemma prefix_sub : fsubmap (open_pre.I_prefix T) I_capture.
Proof. apply fhas_fsubmap => kv hkv. fmap_invert hkv; by fmap_solve. Qed.

Definition forger (LA : Locations) (c : raw_code ('nat × dspr.node))
    (vc : ValidCode LA (open_pre.I_prefix T) c) :
    package I_capture dspr.candidate_export.
Proof.
notypeclasses refine [package LA;
  [ dspr.DRUN ] : { 'unit ~> 'nat × 'bool } (_) {
    candidate ← c ;;
    call [ OCAPTURE ] : { 'nat × dspr.node ~> 'nat × 'bool } candidate
  }
].
ssprove_valid.
eapply valid_injectMap; last exact: vc.
exact: prefix_sub.
Defined.

Definition reduction (LA : Locations) (c : raw_code ('nat × dspr.node))
    (vc : ValidCode LA (open_pre.I_prefix T) c) :
    package (dspr.I_DSPR_prefix T) dspr.candidate_export.
Proof.
notypeclasses refine (mkpackage (loc (forger LA c vc ∘ R_capture)%sep)
  (forger LA c vc ∘ R_capture)%sep _).
eapply valid_sep_link_weak; try exact: pack_valid.
by apply fhas_fsubmap.
Defined.

End Capture.
End open_pre_dspr.

Module open_pre_tcr.
Section Reduction.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)).

Definition R_prefix :
    package (smtcr.I_SMTCR T) (dspr.I_DSPR_prefix T) :=
  [package emptym;
    [ dspr.DQUERY ] : { th_T T × dspr.node ~> th_N T } '(t, x) {
      call [ smtcr.TQUERY ] : { th_T T × th_M T ~> th_N T } (t, encode x)
    };
    [ dspr.DGETPP ] : { 'unit ~> th_PP T } (_) {
      call [ smtcr.GETPP ] : { 'unit ~> th_PP T } tt
    };
    [ EVAL ] : { th_T T × th_M T ~> th_N T } (x) {
      call [ EVAL ] : { th_T T × th_M T ~> th_N T } x
    }
  ].

Definition capture :
    package (smtcr.I_SMTCR T) (open_pre_dspr.I_capture T).
Proof.
notypeclasses refine
  (mkpackage (loc (open_pre_dspr.R_capture T target_class p ts ∘ R_prefix)%sep)
    (open_pre_dspr.R_capture T target_class p ts ∘ R_prefix)%sep _).
eapply valid_sep_link_weak; try exact: pack_valid.
by apply fhas_fsubmap.
Defined.

Definition I_capture := [interface
  [ open_pre.OQUERY ] : { 'unit ~> 'list (th_N T) };
  [ open_pre.OREVEAL ] : { 'unit ~> th_PP T };
  [ open_pre.OOPEN ] : { 'nat ~> dspr.node };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ open_pre_dspr.OCAPTURE ] : { 'nat × dspr.node ~> 'nat × 'bool };
  [ smtcr.CHECK ] : { 'nat × th_M T ~> 'bool }
].

Definition R_capture : package (smtcr.I_SMTCR T) I_capture.
Proof.
notypeclasses refine [package (loc capture);
  [ open_pre.OQUERY ] : { 'unit ~> 'list (th_N T) } (x) {
    resolve capture (mkopsig open_pre.OQUERY 'unit ('list (th_N T))) x
  };
  [ open_pre.OREVEAL ] : { 'unit ~> th_PP T } (x) {
    resolve capture (mkopsig open_pre.OREVEAL 'unit (th_PP T)) x
  };
  [ open_pre.OOPEN ] : { 'nat ~> dspr.node } (x) {
    resolve capture (mkopsig open_pre.OOPEN 'nat dspr.node) x
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } (x) {
    resolve capture (mkopsig EVAL (th_T T × th_M T) (th_N T)) x
  };
  [ open_pre_dspr.OCAPTURE ] : { 'nat × dspr.node ~> 'nat × 'bool } (x) {
    resolve capture
      (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool)) x
  };
  [ smtcr.CHECK ] : { 'nat × th_M T ~> 'bool } (x) {
    call [ smtcr.CHECK ] : { 'nat × th_M T ~> 'bool } x
  }
].
ssprove_valid.
all: match goal with
| |- ValidCode _ _ (resolve _ ?o ?a) =>
    apply (@valid_resolve (loc capture) (smtcr.I_SMTCR T)
      (open_pre_dspr.I_capture T) capture o a (pack_valid capture)); fmap_solve
end.
Defined.

Lemma prefix_sub : fsubmap (open_pre.I_prefix T) I_capture.
Proof. apply fhas_fsubmap => kv hkv. fmap_invert hkv; by fmap_solve. Qed.

Definition forger (LA : Locations) (c : raw_code ('nat × dspr.node))
    (vc : ValidCode LA (open_pre.I_prefix T) c) : package I_capture A_export.
Proof.
notypeclasses refine [package LA;
  [ RUN.1 ] : { 'unit ~> 'bool } (_) {
    candidate ← c ;;
    _ ← call [ open_pre_dspr.OCAPTURE ] :
      { 'nat × dspr.node ~> 'nat × 'bool } candidate ;;
    call [ smtcr.CHECK ] :
      { 'nat × th_M T ~> 'bool } (candidate.1, encode candidate.2)
  }
].
ssprove_valid.
eapply valid_injectMap; last exact: vc.
exact: prefix_sub.
Defined.

Definition reduction (LA : Locations) (c : raw_code ('nat × dspr.node))
    (vc : ValidCode LA (open_pre.I_prefix T) c) :
    package (smtcr.I_SMTCR T) A_export.
Proof.
notypeclasses refine (mkpackage (loc (forger LA c vc ∘ R_capture)%sep)
  (forger LA c vc ∘ R_capture)%sep _).
eapply valid_sep_link_weak; try exact: pack_valid.
by apply fhas_fsubmap.
Defined.

Lemma forger_terminal LA c vc :
  terminal_adversary ('nat × th_M T) smtcr.CHECK (forger LA c vc).
Proof.
exists (candidate ← c ;;
  _ ← call [ open_pre_dspr.OCAPTURE ] :
    { 'nat × dspr.node ~> 'nat × 'bool } candidate ;;
  ret (candidate.1, encode candidate.2)).
by rewrite /forger /terminal_measure /resolve /= coerce_kleisliE !bind_assoc.
Qed.

Lemma capture_check candidate :
  resolve R_capture (mkopsig smtcr.CHECK ('nat × th_M T) 'bool) candidate =
    terminal_measure ('nat × th_M T) smtcr.CHECK (ret candidate).
Proof. by simplify_linking. Qed.

Lemma reduction_terminal LA c vc :
  terminal_adversary ('nat × th_M T) smtcr.CHECK (reduction LA c vc).
Proof.
apply: (terminal_adversary_link ('nat × th_M T) ('nat × th_M T)
  smtcr.CHECK smtcr.CHECK _ _ (fun candidate => ret candidate)).
- exact: forger_terminal.
- exact: capture_check.
Qed.

Lemma reduction_ideal_zero LA c vc :
  Pr' (reduction LA c vc ∘ smtcr.SMTCR_game T target_class p false)%sep true = 0.
Proof.
exact: (smtcr_terminal_ideal_zero T target_class p _
  (reduction_terminal LA c vc)).
Qed.

Lemma reduction_advantage LA c vc :
  AdvOf (smtcr.SMTCR_game T target_class p) (reduction LA c vc) =
    Pr' (reduction LA c vc ∘ smtcr.SMTCR_game T target_class p true)%sep true.
Proof. by rewrite AdvE reduction_ideal_zero subr0 ger0_norm. Qed.

End Reduction.
End open_pre_tcr.

Lemma open_pre_dspr_open_exact (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)) b j :
  code_link
    (resolve (open_pre_dspr.R_capture T target_class p ts)
      (mkopsig open_pre.OOPEN 'nat dspr.node) j)
    (dspr.DSPR_game T encode target_class p b) =
  resolve (open_pre.G_open_pre T encode target_class p ts b)
    (mkopsig open_pre.OOPEN 'nat dspr.node) j.
Proof.
simplify_linking.
congr getr.
apply: functional_extensionality => done.
apply: (@code_link_scheme (open_pre.locations T)).
Qed.

Lemma open_pre_dspr_targets_link (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) b txs :
  code_link (open_pre_dspr.query_targets T txs)
    (dspr.DSPR_game T encode target_class p b) =
  query_list (fun tx =>
    resolve (dspr.DSPR_game T encode target_class p b)
      (mkopsig dspr.DQUERY (th_T T × dspr.node) (th_N T)) tx) txs.
Proof.
rewrite /open_pre_dspr.query_targets query_list_link.
congr (query_list _ txs).
apply: functional_extensionality => tx.
by rewrite /= bind_ret.
Qed.

Lemma open_pre_empty_check (T : thf) (encode : dspr.node -> th_M T)
    b candidate h :
  dfst (Pr_code (open_pre.check_body T encode [::] b candidate) h) true = 0.
Proof.
have hz : dfst (dnull : {distr (bool * heap) / R}) true = 0
  by rewrite dmarginE dlet_null_ext dnullE.
have hzlist (xs : seq dspr.node) : zip ([::] : seq (th_T T)) xs = [::]
  by case: xs.
rewrite /open_pre.check_body Pr_code_get.
case: (get_heap h open_pre.done_loc).
- by rewrite /= Pr_code_sample dlet_null_ext hz.
- rewrite /= Pr_code_get.
  case: (get_heap h open_pre.initialized_loc).
  2: by rewrite /= Pr_code_sample dlet_null_ext hz.
  rewrite /= Pr_code_get.
  case: (get_heap h open_pre.revealed_loc).
  2: by rewrite /= Pr_code_sample dlet_null_ext hz.
  rewrite /= Pr_code_get.
  case: (get_heap h (open_pre.pp_loc T)) => [pp|].
  2: by rewrite /= Pr_code_sample dlet_null_ext hz.
  rewrite /= !Pr_code_get.
  case: (candidate.1 \notin get_heap h open_pre.opened_loc).
  2: by rewrite /= Pr_code_sample dlet_null_ext hz.
  rewrite /= Pr_code_put /open_pre.target_at hzlist /=.
  by rewrite nth_nil Pr_code_ret (dmargin_dunit (_, _) fst) dunit1E.
Qed.

Lemma open_pre_empty_zero (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) LA c vc :
  Pr' (open_pre.canonical_forger T LA c vc ∘
    open_pre.G_open_pre T encode target_class p [::] true)%sep true = 0.
Proof.
apply: (terminal_adversary_zero ('nat × dspr.node) open_pre.OCHECK _ _
  (open_pre.canonical_terminal T LA c vc)).
move=> candidate h.
have he : resolve (open_pre.G_open_pre T encode target_class p [::] true)
    (mkopsig open_pre.OCHECK ('nat × dspr.node) 'bool) candidate =
    open_pre.check_body T encode [::] true candidate by simplify_linking.
rewrite he.
exact: open_pre_empty_check.
Qed.

Lemma open_pre_empty_advantage (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) LA c vc :
  AdvOf (open_pre.G_open_pre T encode target_class p [::])
    (open_pre.canonical_forger T LA c vc) = 0.
Proof.
exact: eq_trans (open_pre.canonical_advantage T encode target_class p [::] LA c vc)
  (open_pre_empty_zero T encode target_class p LA c vc).
Qed.

(** Initial state relation for the static candidate simulator. *)
Section OpenPreInvariant.
Context (T : thf) (ts : seq (th_T T)).
Definition open_pre_dspr_private :=
  [fmap open_pre.pp_loc T; dspr.pp_loc T; dspr.targets_loc T;
    dspr.tweaks_loc T; dspr.revealed_loc; dspr.done_loc].
Definition open_pre_dspr_inv : precond :=
  heap_ignore open_pre_dspr_private
  ⋊ couple_cross (open_pre.pp_loc T) (dspr.pp_loc T) eq
  ⋊ couple_cross open_pre.targets_loc (dspr.targets_loc T)
      (fun xs targets => forall j, getm targets j = open_pre.target_at T ts xs j)
  ⋊ couple_cross open_pre.initialized_loc (dspr.tweaks_loc T)
      (fun initialized tws => tws = if initialized then ts else [::])
  ⋊ couple_cross open_pre.revealed_loc dspr.revealed_loc eq
  ⋊ single_rhs dspr.done_loc (eq false)
  ⋊ couple_lhs open_pre.initialized_loc (open_pre.pp_loc T)
      (fun initialized pp => initialized -> isSome pp)
  ⋊ triple_rhs open_pre.revealed_loc (open_pre.pp_loc T) (dspr.pp_loc T)
      (fun revealed local_pp public_pp => revealed -> local_pp = public_pp)
  ⋊ single_lhs open_pre.done_loc (eq false)
  ⋊ couple_lhs open_pre.initialized_loc open_pre.targets_loc
      (fun initialized xs => size xs = if initialized then size ts else 0%nat)
  ⋊ couple_lhs open_pre.revealed_loc open_pre.initialized_loc
      (fun revealed initialized => revealed -> initialized).
Lemma open_pre_dspr_invariant :
  Invariant (open_pre.locations T)
    (unionm (open_pre.locations T) (dspr.locations T)) open_pre_dspr_inv.
Proof.
rewrite /open_pre_dspr_inv /open_pre_dspr_private.
ssprove_invariant.
all: try reflexivity.
- change (forall j, getm (emptym : {fmap nat -> th_T T * dspr.node}) j =
    open_pre.target_at T ts [::] j).
  move=> j.
  rewrite /open_pre.target_at.
  case: ts => [|t ts']; rewrite /= nth_nil; reflexivity.
- by [].
- by [].
- by [].
Qed.
End OpenPreInvariant.
