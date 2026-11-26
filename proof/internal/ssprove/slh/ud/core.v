(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.core

    Sampling cores of a UD leg. The reduction samples the answers of the
    challenge loop first and the remaining keys second; the hybrid endpoint
    samples all keys at once. *)

From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules.
From Shrincs.internal.ssprove.slh Require Import params bridge.table games sampling.rhl_eq
  wots.schedule ud.model ud.games ud.tables ud.disjoint.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".
Local Opaque dBytes.

Definition ud_hybrid_schedule (s : nat) : seq shrincs_slh_secret_address :=
  slh_secret_schedule ++ slh_ud_schedule s.

Lemma ud_hybrid_schedule_succ s :
  slh_secret_schedule ++ slh_ud_schedule s.+1 = ud_hybrid_schedule s ++ ud_block s.+1.
Proof.
rewrite /ud_hybrid_schedule slh_ud_schedule_succ.
exact: catA.
Qed.

Lemma size_ud_block n : size (ud_block n) = size ud_chains.
Proof. by rewrite /ud_block size_map. Qed.

Lemma ud_hybrid_schedule_def s : ud_hybrid_schedule s = slh_secret_schedule ++ slh_ud_schedule s.
Proof. reflexivity. Qed.

Local Opaque ud_hybrid_schedule ud_block slh_ud_schedule slh_secret_schedule ud_chains.

Lemma slh_sample_keys_nil : slh_sample_keys [::] = ret emptym.
Proof. reflexivity. Qed.

Lemma slh_sample_keys_nil_tail A :
  slh_sample_keys A =
  (ks ← sample_seq (dBytes 16) (size A) ;; ret (keys_stack A ks emptym)).
Proof.
have h := slh_sample_keys_cat A [::].
rewrite cats0 slh_sample_keys_nil in h.
rewrite h.
reflexivity.
Qed.

Lemma bind_congr {A B : choiceType} (c : raw_code A) (f g : A -> raw_code B) :
  (forall a, f a = g a) -> bind c f = bind c g.
Proof. by move=> h; rewrite (boolp.funext h). Qed.

Lemma bind_head_eq {A B : choiceType} (c c' : raw_code A) (k : A -> raw_code B) :
  c = c' -> bind c k = bind c' k.
Proof. by move=> ->. Qed.

Lemma bind_ret_bind {A B C : choiceType} (c : raw_code A) (f : A -> B)
    (k : B -> raw_code C) :
  (b ← (a ← c ;; ret (f a)) ;; k b) = (a ← c ;; k (f a)).
Proof.
rewrite bind_assoc.
reflexivity.
Qed.

Local Opaque slh_sample_keys sample_seq keys_stack.

Lemma ud_hybrid_schedule_avoids s a : a \in ud_hybrid_schedule s -> a \notin ud_block s.+1.
Proof.
rewrite ud_hybrid_schedule_def.
exact: ud_schedule_avoids.
Qed.

Lemma ud_ideal_keys s :
  slh_sample_keys (slh_secret_schedule ++ slh_ud_schedule s.+1) =
  (ksA ← sample_seq (dBytes 16) (size (ud_hybrid_schedule s)) ;;
   ksB ← sample_seq (dBytes 16) (size (ud_block s.+1)) ;;
   ret (keys_stack (ud_block s.+1) ksB (keys_stack (ud_hybrid_schedule s) ksA emptym))).
Proof.
have e1 := slh_sample_keys_cat (ud_hybrid_schedule s) (ud_block s.+1).
rewrite -(ud_hybrid_schedule_succ s) in e1.
rewrite e1.
rewrite (slh_sample_keys_nil_tail (ud_block s.+1)).
have ec : forall ksA ksB,
  keys_stack (ud_hybrid_schedule s) ksA (keys_stack (ud_block s.+1) ksB emptym) =
  keys_stack (ud_block s.+1) ksB (keys_stack (ud_hybrid_schedule s) ksA emptym).
{ move=> ksA ksB.
  symmetry.
  apply: keys_stack_comm => a ha.
  exact: ud_hybrid_schedule_avoids. }
apply: bind_congr => ksA.
rewrite (bind_ret_bind (sample_seq (dBytes 16) (size (ud_block s.+1)))
  (fun ks => keys_stack (ud_block s.+1) ks emptym)
  (fun tB => ret (keys_stack (ud_hybrid_schedule s) ksA tB))).
apply: bind_congr => ksB.
cbv beta.
congr (ret _).
exact: ec ksA ksB.
Qed.

Lemma ud_ideal_core s :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    slh_sample_keys (slh_secret_schedule ++ slh_ud_schedule s.+1)
  ≈ (xs ← sample_seq (dBytes 16) (size ud_chains) ;;
     keys0 ← slh_sample_keys (ud_hybrid_schedule s) ;;
     ret (keys_stack (ud_block s.+1) xs keys0))
  ⦃ eq ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (ud_ideal_keys s)).
have eL : (xs ← sample_seq (dBytes 16) (size ud_chains) ;;
     keys0 ← slh_sample_keys (ud_hybrid_schedule s) ;;
     ret (keys_stack (ud_block s.+1) xs keys0)) =
   (xs ← sample_seq (dBytes 16) (size ud_chains) ;;
    ksA ← sample_seq (dBytes 16) (size (ud_hybrid_schedule s)) ;;
    ret (keys_stack (ud_block s.+1) xs (keys_stack (ud_hybrid_schedule s) ksA emptym))).
{ apply: bind_congr => xs.
  refine (eq_trans (bind_head_eq _ _
    (fun keys0 => ret (keys_stack (ud_block s.+1) xs keys0))
    (slh_sample_keys_nil_tail (ud_hybrid_schedule s))) _).
  exact: (bind_ret_bind (sample_seq (dBytes 16) (size (ud_hybrid_schedule s)))
    (fun ks => keys_stack (ud_hybrid_schedule s) ks emptym)
    (fun keys0 => ret (keys_stack (ud_block s.+1) xs keys0))). }
apply: (rhl_eq_r _ _ _ _ _ eL).
have eS : sample_seq (dBytes 16) (size (ud_block s.+1)) =
  sample_seq (dBytes 16) (size ud_chains) :=
  f_equal (sample_seq (dBytes 16)) (size_ud_block s.+1).
have eR : (ksA ← sample_seq (dBytes 16) (size (ud_hybrid_schedule s)) ;;
    ksB ← sample_seq (dBytes 16) (size (ud_block s.+1)) ;;
    ret (keys_stack (ud_block s.+1) ksB (keys_stack (ud_hybrid_schedule s) ksA emptym))) =
  (ksA ← sample_seq (dBytes 16) (size (ud_hybrid_schedule s)) ;;
    ksB ← sample_seq (dBytes 16) (size ud_chains) ;;
    ret (keys_stack (ud_block s.+1) ksB (keys_stack (ud_hybrid_schedule s) ksA emptym))).
{ apply: bind_congr => ksA.
  exact: (bind_head_eq _ _
    (fun ksB => ret (keys_stack (ud_block s.+1) ksB
       (keys_stack (ud_hybrid_schedule s) ksA emptym))) eS). }
apply: (rhl_eq_l _ _ _ _ _ eR).
exact: (r_swap_scheme_scheme (sample_seq (dBytes 16) (size (ud_hybrid_schedule s)))
  (sample_seq (dBytes 16) (size ud_chains))
  (fun ksA xs => ret (keys_stack (ud_block s.+1) xs (keys_stack (ud_hybrid_schedule s) ksA emptym)))
  (sample_seq_valid _ _ _ _) (sample_seq_valid _ _ _ _)).
Qed.

Lemma ud_ideal_core_bind {C : choiceType} s
    (k : shrincs_slh_secret_table -> raw_code C) :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (keys ← slh_sample_keys (slh_secret_schedule ++ slh_ud_schedule s.+1) ;;
     k keys)
  ≈ (keys ← (xs ← sample_seq (dBytes 16) (size ud_chains) ;;
             keys0 ← slh_sample_keys (ud_hybrid_schedule s) ;;
             ret (keys_stack (ud_block s.+1) xs keys0)) ;;
     k keys)
  ⦃ eq ⦄.
Proof.
eapply r_bind.
- exact: ud_ideal_core.
- move=> a0 a1.
  apply: rpre_hypothesis_rule => h0 h1 e.
  injection e => eh ea.
  subst.
  eapply rpre_weaken_rule; first exact: rreflexivity_rule.
  move=> s0 s1 /=.
  by case=> -> ->.
Qed.

Lemma ud_ideal_core_rev s :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (xs ← sample_seq (dBytes 16) (size ud_chains) ;;
     keys0 ← slh_sample_keys (ud_hybrid_schedule s) ;;
     ret (keys_stack (ud_block s.+1) xs keys0))
  ≈ slh_sample_keys (slh_secret_schedule ++ slh_ud_schedule s.+1)
  ⦃ eq ⦄.
Proof.
apply: (rhl_eq_r _ _ _ _ _ (ud_ideal_keys s)).
have eL : (xs ← sample_seq (dBytes 16) (size ud_chains) ;;
     keys0 ← slh_sample_keys (ud_hybrid_schedule s) ;;
     ret (keys_stack (ud_block s.+1) xs keys0)) =
   (xs ← sample_seq (dBytes 16) (size ud_chains) ;;
    ksA ← sample_seq (dBytes 16) (size (ud_hybrid_schedule s)) ;;
    ret (keys_stack (ud_block s.+1) xs (keys_stack (ud_hybrid_schedule s) ksA emptym))).
{ apply: bind_congr => xs.
  refine (eq_trans (bind_head_eq _ _
    (fun keys0 => ret (keys_stack (ud_block s.+1) xs keys0))
    (slh_sample_keys_nil_tail (ud_hybrid_schedule s))) _).
  exact: (bind_ret_bind (sample_seq (dBytes 16) (size (ud_hybrid_schedule s)))
    (fun ks => keys_stack (ud_hybrid_schedule s) ks emptym)
    (fun keys0 => ret (keys_stack (ud_block s.+1) xs keys0))). }
apply: (rhl_eq_l _ _ _ _ _ eL).
have eS : sample_seq (dBytes 16) (size (ud_block s.+1)) =
  sample_seq (dBytes 16) (size ud_chains) :=
  f_equal (sample_seq (dBytes 16)) (size_ud_block s.+1).
have eR : (ksA ← sample_seq (dBytes 16) (size (ud_hybrid_schedule s)) ;;
    ksB ← sample_seq (dBytes 16) (size (ud_block s.+1)) ;;
    ret (keys_stack (ud_block s.+1) ksB (keys_stack (ud_hybrid_schedule s) ksA emptym))) =
  (ksA ← sample_seq (dBytes 16) (size (ud_hybrid_schedule s)) ;;
    ksB ← sample_seq (dBytes 16) (size ud_chains) ;;
    ret (keys_stack (ud_block s.+1) ksB (keys_stack (ud_hybrid_schedule s) ksA emptym))).
{ apply: bind_congr => ksA.
  exact: (bind_head_eq _ _
    (fun ksB => ret (keys_stack (ud_block s.+1) ksB
       (keys_stack (ud_hybrid_schedule s) ksA emptym))) eS). }
apply: (rhl_eq_r _ _ _ _ _ eR).
exact: (r_swap_scheme_scheme (sample_seq (dBytes 16) (size ud_chains))
  (sample_seq (dBytes 16) (size (ud_hybrid_schedule s)))
  (fun xs ksA => ret (keys_stack (ud_block s.+1) xs (keys_stack (ud_hybrid_schedule s) ksA emptym)))
  (sample_seq_valid _ _ _ _) (sample_seq_valid _ _ _ _)).
Qed.

Lemma ud_ideal_core_rev_bind {C : choiceType} s
    (k : shrincs_slh_secret_table -> raw_code C) :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (keys ← (xs ← sample_seq (dBytes 16) (size ud_chains) ;;
             keys0 ← slh_sample_keys (ud_hybrid_schedule s) ;;
             ret (keys_stack (ud_block s.+1) xs keys0)) ;;
     k keys)
  ≈ (keys ← slh_sample_keys (slh_secret_schedule ++ slh_ud_schedule s.+1) ;;
     k keys)
  ⦃ eq ⦄.
Proof.
eapply r_bind.
- exact: ud_ideal_core_rev.
- move=> a0 a1.
  apply: rpre_hypothesis_rule => h0 h1 e.
  injection e => eh ea.
  subst.
  eapply rpre_weaken_rule; first exact: rreflexivity_rule.
  move=> s0 s1 /=.
  by case=> -> ->.
Qed.
