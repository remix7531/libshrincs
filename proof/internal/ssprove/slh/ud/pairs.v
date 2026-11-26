(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.pairs

    Interleaved pair sampling and the causal swap of the two samples of each
    pair. Whether the pair is swapped depends on the already produced first
    components, so the swap is a bijection of the pair sequences and preserves
    their distribution. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules.
From Shrincs.internal.ssprove.slh Require Import sampling.rhl_eq.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma rhl_assoc_l' {A B D E : choiceType} (P : precond) (Q : postcond D E)
    (c : raw_code A) (f : A -> raw_code B) (g : B -> raw_code D)
    (r : raw_code E) :
  ⊢ ⦃ P ⦄ bind c (fun a => bind (f a) g) ≈ r ⦃ Q ⦄ ->
  ⊢ ⦃ P ⦄ bind (bind c f) g ≈ r ⦃ Q ⦄.
Proof. by rewrite bind_assoc. Qed.

Lemma rhl_assoc_r' {A B D E : choiceType} (P : precond) (Q : postcond D E)
    (l : raw_code D) (c : raw_code A) (f : A -> raw_code B)
    (g : B -> raw_code E) :
  ⊢ ⦃ P ⦄ l ≈ bind c (fun a => bind (f a) g) ⦃ Q ⦄ ->
  ⊢ ⦃ P ⦄ l ≈ bind (bind c f) g ⦃ Q ⦄.
Proof. by rewrite bind_assoc. Qed.

Lemma bind_map {A B C : choiceType} (m : raw_code A) (f : A -> B) (g : B -> C) :
  bind m (fun a => ret (g (f a))) = bind (bind m (fun a => ret (f a))) (fun b => ret (g b)).
Proof. by rewrite bind_assoc. Qed.

Lemma bind_congr' {A B : choiceType} (c : raw_code A) (f g : A -> raw_code B) :
  (forall a, f a = g a) -> bind c f = bind c g.
Proof. by move=> h; rewrite (boolp.funext h). Qed.

Section Pairs.
Context {A : choice_type} (d : dist A).
Context (hd : ValidCode emptym [interface] d).

Fixpoint IP (n : nat) : raw_code (chList (A × A)) :=
  match n with
  | 0 => ret [::]
  | n'.+1 =>
      x ← d ;;
      z ← d ;;
      ps ← IP n' ;;
      ret ((x, z) :: ps)
  end.

(** Swap each pair when [sel] holds on the first components so far. *)
Fixpoint perm (sel : seq A -> bool) (acc : seq A) (ps : seq (A * A)) :
    seq (A * A) :=
  match ps with
  | [::] => [::]
  | (x, z) :: ps' =>
      let p := if sel acc then (x, z) else (z, x) in
      p :: perm sel (rcons acc p.1) ps'
  end.

Lemma IP_succ n :
  IP n.+1 = (x ← d ;; z ← d ;; ps ← IP n ;; ret ((x, z) :: ps)).
Proof. reflexivity. Qed.

Lemma r_perm n sel acc :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (ps ← IP n ;; ret (perm sel acc ps)) ≈ IP n ⦃ eq ⦄.
Proof.
elim: n acc => [|n ih] acc.
- exact: rreflexivity_rule.
- rewrite IP_succ.
  case hb: (sel acc).
  + apply: rhl_assoc_l'.
    eapply r_scheme_bind; first exact: hd.
    move=> x.
    apply: rhl_assoc_l'.
    eapply r_scheme_bind; first exact: hd.
    move=> z.
    apply: rhl_assoc_l'.
    have eL : (a ← IP n ;; ps ← ret ((x, z) :: a) ;; ret (perm sel acc ps)) =
      (l ← (ps ← IP n ;; ret (perm sel (rcons acc x) ps)) ;; ret ((x, z) :: l)).
    { refine (eq_trans (bind_congr' (IP n)
        (fun a => ps ← ret ((x, z) :: a) ;; ret (perm sel acc ps))
        (fun a => ret ((x, z) :: perm sel (rcons acc x) a)) _)
        (bind_map (IP n) (perm sel (rcons acc x)) (cons (x, z)))).
      move=> a.
      by rewrite /= hb. }
    apply: (rhl_eq_l _ _ _ _ _ eL).
    eapply r_bind; first exact: (ih (rcons acc x)).
    move=> l l'.
    apply: rpre_hypothesis_rule => h0 h1 e.
    injection e => eh el.
    subst.
    eapply rpre_weaken_rule; first exact: rreflexivity_rule.
    move=> s0 s1 /=.
    by case=> -> ->.
  + have eFlat : (ps ← (x ← d ;; z ← d ;; ps ← IP n ;; ret ((x, z) :: ps)) ;;
        ret (perm sel acc ps)) =
      (a ← d ;; b ← d ;; ps ← IP n ;; ret (perm sel acc ((a, b) :: ps))).
    { repeat setoid_rewrite bind_assoc.
      reflexivity. }
    apply: (rhl_eq_l _ _ _ _ _ eFlat).
    eapply r_transL.
    { exact: (r_swap_scheme_scheme d d
        (fun b a => ps ← IP n ;; ret (perm sel acc ((a, b) :: ps))) hd hd). }
    eapply r_scheme_bind; first exact: hd.
    move=> x.
    eapply r_scheme_bind; first exact: hd.
    move=> y.
    have eL : (ps ← IP n ;; ret (perm sel acc ((y, x) :: ps))) =
      (l ← (ps ← IP n ;; ret (perm sel (rcons acc x) ps)) ;; ret ((x, y) :: l)).
    { refine (eq_trans (bind_congr' (IP n)
        (fun a => ret (perm sel acc ((y, x) :: a)))
        (fun a => ret ((x, y) :: perm sel (rcons acc x) a)) _)
        (bind_map (IP n) (perm sel (rcons acc x)) (cons (x, y)))).
      move=> a.
      by rewrite /= hb. }
    apply: (rhl_eq_l _ _ _ _ _ eL).
    eapply r_bind; first exact: (ih (rcons acc x)).
    move=> l l'.
    apply: rpre_hypothesis_rule => h0 h1 e.
    injection e => eh el.
    subst.
    eapply rpre_weaken_rule; first exact: rreflexivity_rule.
    move=> s0 s1 /=.
    by case=> -> ->.
Qed.

Lemma sample_seq_succ n :
  sample_seq d n.+1 = (x ← d ;; xs ← sample_seq d n ;; ret (x :: xs)).
Proof. reflexivity. Qed.

Lemma r_inter n :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (xs ← sample_seq d n ;; zs ← sample_seq d n ;; ret (xs, zs))
  ≈ (ps ← IP n ;; ret (unzip1 ps, unzip2 ps)) ⦃ eq ⦄.
Proof.
elim: n => [|n ih].
- exact: rreflexivity_rule.
- rewrite IP_succ !sample_seq_succ.
  have eFlat : (xs ← (x ← d ;; xs ← sample_seq d n ;; ret (x :: xs)) ;;
      zs ← (z ← d ;; zs ← sample_seq d n ;; ret (z :: zs)) ;; ret (xs, zs)) =
    (x ← d ;; xs ← sample_seq d n ;; z ← d ;; zs ← sample_seq d n ;;
      ret (x :: xs, z :: zs)).
  { repeat setoid_rewrite bind_assoc.
    reflexivity. }
  apply: (rhl_eq_l _ _ _ _ _ eFlat).
  apply: rhl_assoc_r'.
  eapply r_scheme_bind; first exact: hd.
  move=> x.
  apply: rhl_assoc_r'.
  eapply r_transL.
  { exact: (r_swap_scheme_scheme d (sample_seq d n)
      (fun z xs => zs ← sample_seq d n ;; ret (x :: xs, z :: zs))
      hd (sample_seq_valid d emptym [interface] n)). }
  eapply r_scheme_bind; first exact: hd.
  move=> z.
  apply: rhl_assoc_r'.
  have eL : (xs ← sample_seq d n ;; zs ← sample_seq d n ;; ret (x :: xs, z :: zs)) =
    (p ← (xs ← sample_seq d n ;; zs ← sample_seq d n ;; ret (xs, zs)) ;;
      ret (x :: p.1, z :: p.2)).
  { repeat setoid_rewrite bind_assoc.
    reflexivity. }
  have eR : (ps ← IP n ;; ret (unzip1 ((x, z) :: ps), unzip2 ((x, z) :: ps))) =
    (p ← (ps ← IP n ;; ret (unzip1 ps, unzip2 ps)) ;; ret (x :: p.1, z :: p.2)).
  { exact: (bind_map (IP n) (fun ps => (unzip1 ps, unzip2 ps))
      (fun p => (x :: p.1, z :: p.2))). }
  apply: (rhl_eq_l _ _ _ _ _ eL).
  apply: (rhl_eq_r _ _ _ _ _ eR).
  eapply r_bind; first exact: ih.
  move=> p p'.
  apply: rpre_hypothesis_rule => h0 h1 e.
  injection e => eh ep.
  subst.
  eapply rpre_weaken_rule; first exact: rreflexivity_rule.
  move=> s0 s1 /=.
  by case=> -> ->.
Qed.

End Pairs.
Lemma sample_seq_succ' {A : choice_type} (d : dist A) n :
  sample_seq d n.+1 = (x ← d ;; xs ← sample_seq d n ;; ret (x :: xs)).
Proof. reflexivity. Qed.

Section Part.
Context {A : choice_type} (d : dist A).
Context (hd : ValidCode emptym [interface] d).
Context {T : Type}.

(** Split a sample list along a predicate on the schedule. *)
Fixpoint part (P : pred T) (L : seq T) (ks : seq A) : seq A * seq A :=
  match L, ks with
  | a :: L', k :: ks' =>
      let r := part P L' ks' in
      if P a then (r.1, k :: r.2) else (k :: r.1, r.2)
  | _, _ => ([::], [::])
  end.

Lemma part_cons_t (P : pred T) a L k ks :
  P a -> part P (a :: L) (k :: ks) =
  ((part P L ks).1, k :: (part P L ks).2).
Proof. by move=> h /=; rewrite h. Qed.

Lemma part_cons_f (P : pred T) a L k ks :
  ~~ P a -> part P (a :: L) (k :: ks) =
  (k :: (part P L ks).1, (part P L ks).2).
Proof. by move=> h /=; rewrite (negbTE h). Qed.

Lemma r_part (P : pred T) (L : seq T) :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (ks ← sample_seq d (size L) ;; ret (part P L ks))
  ≈ (kn ← sample_seq d (size [seq a <- L | ~~ P a]) ;;
     kp ← sample_seq d (size [seq a <- L | P a]) ;; ret (kn, kp)) ⦃ eq ⦄.
Proof.
elim: L => [|a L ih].
- exact: rreflexivity_rule.
- have hs : size (a :: L) = (size L).+1 := erefl.
  rewrite hs.
  case hP: (P a).
  + have hn : size [seq b <- a :: L | ~~ P b] = size [seq b <- L | ~~ P b]
      by rewrite /= hP.
    have hp : size [seq b <- a :: L | P b] = (size [seq b <- L | P b]).+1
      by rewrite /= hP.
    rewrite hn hp (sample_seq_succ' d (size L))
      (sample_seq_succ' d (size [seq b <- L | P b])).
    have eL : (ks ← (x ← d ;; xs ← sample_seq d (size L) ;; ret (x :: xs)) ;;
        ret (part P (a :: L) ks)) =
      (x ← d ;; xs ← sample_seq d (size L) ;;
        ret ((part P L xs).1, x :: (part P L xs).2)).
    { repeat setoid_rewrite bind_assoc.
      apply: bind_congr' => x.
      apply: bind_congr' => xs.
      change (ret (part P (a :: L) (x :: xs)) =
        ret ((part P L xs).1, x :: (part P L xs).2)).
      by rewrite (part_cons_t P a L x xs hP). }
    have eR : (kn ← sample_seq d (size [seq b <- L | ~~ P b]) ;;
        kp ← (x ← d ;; xs ← sample_seq d (size [seq b <- L | P b]) ;;
          ret (x :: xs)) ;; ret (kn, kp)) =
      (kn ← sample_seq d (size [seq b <- L | ~~ P b]) ;; x ← d ;;
        xs ← sample_seq d (size [seq b <- L | P b]) ;; ret (kn, x :: xs)).
    { repeat setoid_rewrite bind_assoc.
      reflexivity. }
    apply: (rhl_eq_l _ _ _ _ _ eL).
    apply: (rhl_eq_r _ _ _ _ _ eR).
    eapply r_transR.
    1: { exact: (r_swap_scheme_scheme d
        (sample_seq d (size [seq b <- L | ~~ P b]))
        (fun x kn => xs ← sample_seq d (size [seq b <- L | P b]) ;;
          ret (kn, x :: xs)) hd (sample_seq_valid d emptym [interface] _)). }
    eapply r_scheme_bind; first exact: hd.
    move=> x.
    have eL2 : (xs ← sample_seq d (size L) ;; ret ((part P L xs).1, x :: (part P L xs).2)) =
      (p ← (xs ← sample_seq d (size L) ;; ret (part P L xs)) ;; ret (p.1, x :: p.2)).
    { repeat setoid_rewrite bind_assoc.
      reflexivity. }
    have eR2 : (kn ← sample_seq d (size [seq b <- L | ~~ P b]) ;;
        xs ← sample_seq d (size [seq b <- L | P b]) ;; ret (kn, x :: xs)) =
      (p ← (kn ← sample_seq d (size [seq b <- L | ~~ P b]) ;;
        kp ← sample_seq d (size [seq b <- L | P b]) ;; ret (kn, kp)) ;;
        ret (p.1, x :: p.2)).
    { repeat setoid_rewrite bind_assoc.
      reflexivity. }
    apply: (rhl_eq_l _ _ _ _ _ eL2).
    apply: (rhl_eq_r _ _ _ _ _ eR2).
    eapply r_bind; first exact: ih.
    move=> p p'.
    apply: rpre_hypothesis_rule => h0 h1 e.
    injection e => eh ep.
    subst.
    eapply rpre_weaken_rule; first exact: rreflexivity_rule.
    move=> s0 s1 /=.
    by case=> -> ->.
  + have hn : size [seq b <- a :: L | ~~ P b] = (size [seq b <- L | ~~ P b]).+1
      by rewrite /= hP.
    have hp : size [seq b <- a :: L | P b] = size [seq b <- L | P b]
      by rewrite /= hP.
    have hPn : ~~ P a by rewrite hP.
    rewrite hn hp (sample_seq_succ' d (size L))
      (sample_seq_succ' d (size [seq b <- L | ~~ P b])).
    have eL : (ks ← (x ← d ;; xs ← sample_seq d (size L) ;; ret (x :: xs)) ;;
        ret (part P (a :: L) ks)) =
      (x ← d ;; xs ← sample_seq d (size L) ;;
        ret (x :: (part P L xs).1, (part P L xs).2)).
    { repeat setoid_rewrite bind_assoc.
      apply: bind_congr' => x.
      apply: bind_congr' => xs.
      change (ret (part P (a :: L) (x :: xs)) =
        ret (x :: (part P L xs).1, (part P L xs).2)).
      by rewrite (part_cons_f P a L x xs hPn). }
    have eR : (kn ← (x ← d ;; kn' ← sample_seq d (size [seq b <- L | ~~ P b]) ;;
          ret (x :: kn')) ;;
        kp ← sample_seq d (size [seq b <- L | P b]) ;; ret (kn, kp)) =
      (x ← d ;; kn' ← sample_seq d (size [seq b <- L | ~~ P b]) ;;
        kp ← sample_seq d (size [seq b <- L | P b]) ;; ret (x :: kn', kp)).
    { repeat setoid_rewrite bind_assoc.
      reflexivity. }
    apply: (rhl_eq_l _ _ _ _ _ eL).
    apply: (rhl_eq_r _ _ _ _ _ eR).
    eapply r_scheme_bind; first exact: hd.
    move=> x.
    have eL2 : (xs ← sample_seq d (size L) ;;
        ret (x :: (part P L xs).1, (part P L xs).2)) =
      (p ← (xs ← sample_seq d (size L) ;; ret (part P L xs)) ;;
        ret (x :: p.1, p.2)).
    { repeat setoid_rewrite bind_assoc.
      reflexivity. }
    have eR2 : (kn' ← sample_seq d (size [seq b <- L | ~~ P b]) ;;
        kp ← sample_seq d (size [seq b <- L | P b]) ;; ret (x :: kn', kp)) =
      (p ← (kn ← sample_seq d (size [seq b <- L | ~~ P b]) ;;
        kp ← sample_seq d (size [seq b <- L | P b]) ;; ret (kn, kp)) ;;
        ret (x :: p.1, p.2)).
    { repeat setoid_rewrite bind_assoc.
      reflexivity. }
    apply: (rhl_eq_l _ _ _ _ _ eL2).
    apply: (rhl_eq_r _ _ _ _ _ eR2).
    eapply r_bind; first exact: ih.
    move=> p p'.
    apply: rpre_hypothesis_rule => h0 h1 e.
    injection e => eh ep.
    subst.
    eapply rpre_weaken_rule; first exact: rreflexivity_rule.
    move=> s0 s1 /=.
    by case=> -> ->.
Qed.

End Part.
