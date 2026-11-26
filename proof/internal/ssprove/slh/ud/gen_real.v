(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.gen_real

    Generation of the real UD leg: the reduction linked with the real batch
    game stores a state that the generation of hybrid [s] relates to by the
    invariant [ud_inv_real], the agreement of [ud.real_inv]. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.static_batch.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.model bridge.table games wots.classes wots.schedule sampling.rhl_eq
  ud.model ud.games ud.tables ud.disjoint ud.loop ud.core ud.static ud.reduction
  ud.resolve ud.pairs ud.align ud.merge_tables ud.merge sampling.th_form
  ud.real_inv ud.agree ud.gen_ideal ud.state_agree.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma keys_stack_part_nu (P : pred shrincs_slh_secret_address) L ks
    (base : shrincs_slh_secret_table) :
  keys_stack L ks base =
  keys_stack [seq a <- L | ~~ P a] (part P L ks).1
    (keys_stack [seq a <- L | P a] (part P L ks).2 base).
Proof.
elim: L ks => [|a L ih] [|k ks] //=.
- by rewrite !keys_stack_nil.
- rewrite (ih ks).
  case hP: (P a) => /=.
  + have hna : a \notin [seq b <- L | ~~ P b].
    { by rewrite mem_filter hP. }
    rewrite (keys_stack_setm [seq b <- L | ~~ P b] (part P L ks).1 a k _ hna).
    reflexivity.
  + reflexivity.
Qed.

Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  ud_hybrid_schedule ud_block sample_seq keys_stack dBytes.

Definition ud_kg_of s (p : seq (bytes 16) * seq (bytes 16)) :
    shrincs_slh_secret_table :=
  ud_kG s p.1 p.2.

Lemma ud_split_keys s :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    slh_sample_keys (ud_hybrid_schedule s)
  ≈ (kn ← sample_seq (dBytes 16) (size (ud_rest s)) ;;
     E ← sample_seq (dBytes 16) (size ud_chains) ;;
     ret (ud_kG s kn E))
  ⦃ eq ⦄.
Proof.
rewrite (slh_sample_keys_nil_tail (ud_hybrid_schedule s)).
have eL : (ks ← sample_seq (dBytes 16) (size (ud_hybrid_schedule s)) ;;
    ret (keys_stack (ud_hybrid_schedule s) ks emptym)) =
  (p ← (ks ← sample_seq (dBytes 16) (size (ud_hybrid_schedule s)) ;;
    ret (part (ud_pred s) (ud_hybrid_schedule s) ks)) ;;
   ret (keys_stack [seq a <- ud_hybrid_schedule s | ~~ ud_pred s a] p.1
     (keys_stack [seq a <- ud_hybrid_schedule s | ud_pred s a] p.2 emptym))).
{ rewrite bind_assoc.
  apply: bind_congr' => ks.
  rewrite (keys_stack_part_nu (ud_pred s) (ud_hybrid_schedule s) ks emptym).
  reflexivity. }
apply: (rhl_eq_l _ _ _ _ _ eL).
have hf : [seq a <- ud_hybrid_schedule s | ud_pred s a] = ud_pblk s := ud_hybrid_schedule_filter s.
have hsz : size [seq a <- ud_hybrid_schedule s | ud_pred s a] = size ud_chains.
{ by rewrite hf size_pblk. }
have eR : (kn ← sample_seq (dBytes 16) (size (ud_rest s)) ;;
    E ← sample_seq (dBytes 16) (size ud_chains) ;;
    ret (ud_kG s kn E)) =
  (p ← (kn ← sample_seq (dBytes 16) (size [seq a <- ud_hybrid_schedule s | ~~ ud_pred s a]) ;;
    kp ← sample_seq (dBytes 16) (size [seq a <- ud_hybrid_schedule s | ud_pred s a]) ;;
    ret (kn, kp)) ;;
   ret (keys_stack [seq a <- ud_hybrid_schedule s | ~~ ud_pred s a] p.1
     (keys_stack [seq a <- ud_hybrid_schedule s | ud_pred s a] p.2 emptym))).
{ rewrite hsz.
  repeat setoid_rewrite bind_assoc.
  apply: bind_congr' => kn.
  apply: bind_congr' => E.
  rewrite /ud_kG /ud_rest hf.
  reflexivity. }
apply: (rhl_eq_r _ _ _ _ _ eR).
have hd : ValidCode emptym [interface] (dBytes 16) := sample_bytes_valid 16.
eapply r_bind.
- exact: (r_part (dBytes 16) hd (ud_pred s) (ud_hybrid_schedule s)).
- move=> a0 a1.
  apply: rpre_hypothesis_rule => h0 h1 e.
  injection e => eh ep.
  subst.
  eapply rpre_weaken_rule; first exact: rreflexivity_rule.
  move=> s0 s1 /=.
  by case=> -> ->.
Qed.

(** Symmetry of the distribution equalities. *)
Lemma r_sym_eq {A : choiceType} (c0 c1 : raw_code A) :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄ c0 ≈ c1 ⦃ eq ⦄ ->
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄ c1 ≈ c0 ⦃ eq ⦄.
Proof.
move=> h.
apply: rsymmetry.
eapply rpost_weaken_rule.
- eapply rpre_weaken_rule; first exact: h.
  move=> s0 s1 /=.
  by move=> ->.
- move=> [a0 h0] [a1 h1] /= e.
  by rewrite e.
Qed.

Lemma r_dead_seq_L {B C : choiceType} n (c0 : raw_code B) (c1 : raw_code C)
    (pre : precond) (post : postcond B C) :
  ⊢ ⦃ pre ⦄ c0 ≈ c1 ⦃ post ⦄ ->
  ⊢ ⦃ pre ⦄ (_ ← sample_seq (dBytes 16) n ;; c0) ≈ c1 ⦃ post ⦄.
Proof.
move=> h.
elim: n => [|n ih].
- exact: h.
- have e : (_ ← sample_seq (dBytes 16) n.+1 ;; c0) =
    (_ ← dBytes 16 ;; _ ← sample_seq (dBytes 16) n ;; c0).
  { rewrite sample_seq_succ'.
    repeat setoid_rewrite bind_assoc.
    reflexivity. }
  rewrite e.
  apply: r_dead_bytes_L.
  exact: ih.
Qed.

Lemma zip_unzip' {A : Type} (ps : seq (A * A)) :
  zip (unzip1 ps) (unzip2 ps) = ps.
Proof. by elim: ps => [|[x z] ps ih] //=; rewrite ih. Qed.

Lemma size_perm {A : choice_type} sel acc (ps : seq (A * A)) :
  size (perm sel acc ps) = size ps.
Proof.
elim: ps acc => [|[x z] ps ih] acc //=.
by rewrite ih.
Qed.

Lemma perm_nth {A : choice_type} (a0 : A) sel (ps : seq (A * A)) acc k :
  k < size ps ->
  nth a0 (unzip1 (perm sel acc ps)) k =
  if sel (acc ++ take k (unzip1 (perm sel acc ps)))
  then (nth (a0, a0) ps k).1 else (nth (a0, a0) ps k).2.
Proof.
elim: ps acc k => [|[x z] ps ih] acc k //=.
case: k => [|k] hk /=.
- by rewrite cats0; case: (sel acc).
- have hk' : k < size ps by [].
  rewrite (ih _ k hk').
  case hs: (sel acc) => /=.
  + by rewrite -cat_rcons.
  + by rewrite -cat_rcons.
Qed.

Lemma ud_merged_perm s pp kn (ps : seq (bytes 16 * bytes 16)) :
  ud_merged s pp kn (unzip1 (perm (ud_sel s pp kn) [::] ps))
    (unzip1 ps) (unzip2 ps).
Proof.
move=> k hk.
have hs : size (unzip1 (perm (ud_sel s pp kn) [::] ps)) = size ps.
{ by rewrite /unzip1 size_map size_perm. }
have hk' : k < size ps by rewrite -hs.
rewrite (perm_nth (zeros 16) (ud_sel s pp kn) ps [::] k hk') /=.
have e1 : nth (zeros 16) (unzip1 ps) k = (nth (zeros 16, zeros 16) ps k).1.
{ by rewrite /unzip1 (nth_map (zeros 16, zeros 16)). }
have e2 : nth (zeros 16) (unzip2 ps) k = (nth (zeros 16, zeros 16) ps k).2.
{ by rewrite /unzip2 (nth_map (zeros 16, zeros 16)). }
rewrite e1 e2.
set E := unzip1 (perm _ _ _).
have et : take k E = take k E by [].
reflexivity.
Qed.

Lemma r_bind_eq {A C : choiceType} (c0 c1 : raw_code A) (F : A -> raw_code C) :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄ c0 ≈ c1 ⦃ eq ⦄ ->
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄ (a ← c0 ;; F a) ≈ (a ← c1 ;; F a) ⦃ eq ⦄.
Proof.
move=> h.
eapply r_bind; first exact: h.
move=> a0 a1.
apply: rpre_hypothesis_rule => h0 h1 e.
injection e => eh ep.
subst.
eapply rpre_weaken_rule; first exact: rreflexivity_rule.
move=> s0 s1 /=.
by case=> -> ->.
Qed.

Definition ud_merge s pp kn (X Z : seq (bytes 16)) : seq (bytes 16) :=
  unzip1 (perm (ud_sel s pp kn) [::] (zip X Z)).

Lemma merge_core_gen {C : choiceType} (n : nat)
    (sel : seq (bytes 16) -> bool) (k : seq (bytes 16) -> raw_code C) :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (E ← sample_seq (dBytes 16) n ;; k E)
  ≈ (X ← sample_seq (dBytes 16) n ;;
     Z ← sample_seq (dBytes 16) n ;;
     k (unzip1 (perm sel [::] (zip X Z))))
  ⦃ eq ⦄.
Proof.
have hd : ValidCode emptym [interface] (dBytes 16) := sample_bytes_valid 16.
have hn_valid : ValidCode emptym [interface] (sample_seq (dBytes 16) n) :=
  sample_seq_valid (dBytes 16) emptym [interface] n.
(* the left side with a dead second sample *)
have hdead : ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (E ← sample_seq (dBytes 16) n ;; _ ← sample_seq (dBytes 16) n ;; k E)
  ≈ (E ← sample_seq (dBytes 16) n ;; k E) ⦃ eq ⦄.
{ eapply r_scheme_bind; first exact: hn_valid.
  move=> E.
  apply: r_dead_seq_L.
  exact: rreflexivity_rule. }
set IPn := IP (dBytes 16) n.
have E12 : ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (E ← sample_seq (dBytes 16) n ;; _ ← sample_seq (dBytes 16) n ;; k E)
  ≈ (ps ← IPn ;; k (unzip1 ps)) ⦃ eq ⦄.
{ have eL : (E ← sample_seq (dBytes 16) n ;; _ ← sample_seq (dBytes 16) n ;; k E) =
    (p ← (E ← sample_seq (dBytes 16) n ;; O ← sample_seq (dBytes 16) n ;;
      ret (E, O)) ;; k p.1).
  { repeat setoid_rewrite bind_assoc.
    reflexivity. }
  have eR : (ps ← IPn ;; k (unzip1 ps)) =
    (q ← (ps ← IPn ;; ret (unzip1 ps, unzip2 ps)) ;; k q.1).
  { repeat setoid_rewrite bind_assoc.
    reflexivity. }
  apply: (rhl_eq_l _ _ _ _ _ eL).
  apply: (rhl_eq_r _ _ _ _ _ eR).
  exact: (r_bind_eq _ _ (fun p => k p.1) (r_inter (dBytes 16) hd n)). }
have E32 : ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (ps ← IPn ;; k (unzip1 (perm sel [::] ps)))
  ≈ (ps ← IPn ;; k (unzip1 ps)) ⦃ eq ⦄.
{ have eL : (ps ← IPn ;; k (unzip1 (perm sel [::] ps))) =
    (ps' ← (ps ← IPn ;; ret (perm sel [::] ps)) ;; k (unzip1 ps')).
  { repeat setoid_rewrite bind_assoc.
    reflexivity. }
  apply: (rhl_eq_l _ _ _ _ _ eL).
  exact: (r_bind_eq _ _ (fun ps' => k (unzip1 ps'))
    (r_perm (dBytes 16) hd n sel [::])). }
have E43 : ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (X ← sample_seq (dBytes 16) n ;; Z ← sample_seq (dBytes 16) n ;;
      k (unzip1 (perm sel [::] (zip X Z))))
  ≈ (ps ← IPn ;; k (unzip1 (perm sel [::] ps))) ⦃ eq ⦄.
{ have eL : (X ← sample_seq (dBytes 16) n ;; Z ← sample_seq (dBytes 16) n ;;
      k (unzip1 (perm sel [::] (zip X Z)))) =
    (p ← (X ← sample_seq (dBytes 16) n ;; Z ← sample_seq (dBytes 16) n ;;
      ret (X, Z)) ;; k (unzip1 (perm sel [::] (zip p.1 p.2)))).
  { repeat setoid_rewrite bind_assoc.
    reflexivity. }
  have eR : (ps ← IPn ;; k (unzip1 (perm sel [::] ps))) =
    (q ← (ps ← IPn ;; ret (unzip1 ps, unzip2 ps)) ;;
      k (unzip1 (perm sel [::] (zip q.1 q.2)))).
  { repeat setoid_rewrite bind_assoc.
    apply: bind_congr' => ps.
    by rewrite /= zip_unzip'. }
  apply: (rhl_eq_l _ _ _ _ _ eL).
  apply: (rhl_eq_r _ _ _ _ _ eR).
  exact: (r_bind_eq _ _ (fun q => k (unzip1 (perm sel [::] (zip q.1 q.2))))
    (r_inter (dBytes 16) hd n)). }
eapply r_transL; first exact: hdead.
eapply r_transR; first exact: (r_sym_eq _ _ E43).
eapply r_transR; first exact: (r_sym_eq _ _ E32).
exact: E12.
Qed.

Lemma ud_merge_core {C : choiceType} s pp kn
    (k : seq (bytes 16) -> raw_code C) :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (E ← sample_seq (dBytes 16) (size ud_chains) ;; k E)
  ≈ (X ← sample_seq (dBytes 16) (size ud_chains) ;;
     Z ← sample_seq (dBytes 16) (size ud_chains) ;;
     k (ud_merge s pp kn X Z))
  ⦃ eq ⦄.
Proof. exact: merge_core_gen. Qed.

Lemma th_wots_hash pp a i s (x : bytes 16) :
  Th pp (slh_wots_hash_tweak a i s) x =
  shrincs_slh_sha256_hash pp (shrincs_slh_wots_hash_address a i s) [:: x].
Proof.
symmetry.
refine (etrans (shrincs_slh_sha256_hash_Th pp
  (shrincs_slh_wots_hash_address a i s) [:: x] erefl) _).
reflexivity.
Qed.

Lemma ud_answers_map pp s (L : seq (shrincs_slh_coord * nat)) (xs : seq (bytes 16)) :
  ud_answers true pp [seq Some (slh_wots_hash_tweak ai.1 ai.2 s) | ai <- L] xs =
  [seq shrincs_slh_sha256_hash pp
    (shrincs_slh_wots_hash_address c.1.1 c.1.2 s) [:: c.2]
  | c <- zip L xs].
Proof.
elim: L xs => [|ai L ih] [|x xs] //=.
by rewrite ih.
Qed.

Lemma ud_answers_ys s pp xs :
  ud_answers true pp (ud_queries s) xs = ud_ys s pp xs.
Proof. exact: ud_answers_map. Qed.

Lemma r_bind_eq' {A C : choiceType} (c0 c1 : raw_code A) (F G : A -> raw_code C)
    (post : postcond C C) :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄ c0 ≈ c1 ⦃ eq ⦄ ->
  (forall a, ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄ F a ≈ G a ⦃ eq ⦄) ->
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄ (a ← c0 ;; F a) ≈ (a ← c1 ;; G a) ⦃ eq ⦄.
Proof.
move=> h hk.
eapply r_bind; first exact: h.
move=> a0 a1.
apply: rpre_hypothesis_rule => h0 h1 e.
injection e => eh ep.
subst.
eapply rpre_weaken_rule; first exact: (hk a1).
move=> s0 s1 /=.
by case=> -> ->.
Qed.

Lemma ud_split_keys_bind {C : choiceType} s (k : shrincs_slh_secret_table -> raw_code C) :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (keys ← slh_sample_keys (ud_hybrid_schedule s) ;; k keys)
  ≈ (kn ← sample_seq (dBytes 16) (size (ud_rest s)) ;;
     E ← sample_seq (dBytes 16) (size ud_chains) ;;
     k (ud_kG s kn E))
  ⦃ eq ⦄.
Proof.
have e : (kn ← sample_seq (dBytes 16) (size (ud_rest s)) ;;
    E ← sample_seq (dBytes 16) (size ud_chains) ;; k (ud_kG s kn E)) =
  (keys ← (kn ← sample_seq (dBytes 16) (size (ud_rest s)) ;;
    E ← sample_seq (dBytes 16) (size ud_chains) ;; ret (ud_kG s kn E)) ;; k keys).
{ repeat setoid_rewrite bind_assoc.
  reflexivity. }
apply: (rhl_eq_r _ _ _ _ _ e).
exact: (r_bind_eq _ _ k (ud_split_keys s)).
Qed.

(** The keys of the hybrid: sample the hidden values first, then split. *)
Lemma ud_lhs_keys {C : choiceType} s pp (k : shrincs_slh_secret_table -> raw_code C) :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (keys ← slh_sample_keys (ud_hybrid_schedule s) ;; k keys)
  ≈ (X ← sample_seq (dBytes 16) (size ud_chains) ;;
     kn ← sample_seq (dBytes 16) (size (ud_rest s)) ;;
     Z ← sample_seq (dBytes 16) (size ud_chains) ;;
     k (ud_kG s kn (ud_merge s pp kn X Z)))
  ⦃ eq ⦄.
Proof.
have hd : ValidCode emptym [interface] (dBytes 16) := sample_bytes_valid 16.
have hn : forall m, ValidCode emptym [interface] (sample_seq (dBytes 16) m) :=
  fun m => sample_seq_valid (dBytes 16) emptym [interface] m.
eapply r_transR.
{ exact: (r_swap_scheme_scheme (sample_seq (dBytes 16) (size (ud_rest s)))
    (sample_seq (dBytes 16) (size ud_chains))
    (fun kn X => Z ← sample_seq (dBytes 16) (size ud_chains) ;;
      k (ud_kG s kn (ud_merge s pp kn X Z)))
    (hn _) (hn _)). }
(* now the right side is sampled kn, X, Z *)
eapply r_transL.
{ exact: (r_sym_eq _ _ (ud_split_keys_bind s k)). }
eapply r_scheme_bind; first exact: (hn _).
move=> kn.
exact: (ud_merge_core s pp kn (fun E => k (ud_kG s kn E))).
Qed.

(** A sample list has the requested length, and both sides agree on it. *)
Lemma r_sample_seq_size (P : precond) n :
  ⊢ ⦃ P ⦄
    sample_seq (dBytes 16) n ≈ sample_seq (dBytes 16) n
  ⦃ λ '(a, h0) '(b, h1), a = b /\ size a = n /\ P (h0, h1) ⦄.
Proof.
have hd : ValidCode emptym [interface] (dBytes 16) := sample_bytes_valid 16.
elim: n => [|n ih].
- apply: r_ret => h0 h1 e.
  by split.
- rewrite sample_seq_succ'.
  eapply r_scheme_bind; first exact: hd.
  move=> x.
  eapply r_bind; first exact: ih.
  move=> a b.
  apply: r_ret => g0 g1 [ea [hsz hP]].
  subst b.
  split; first reflexivity.
  split; first by rewrite /= hsz.
  exact: hP.
Qed.

Local Opaque ud_chains ud_hybrid_schedule ud_block ud_pblk ud_rest.

Lemma ud_agree_real s pk kn xs Z :
  s < slh_chain_base.-1 ->
  size xs = size ud_chains -> size Z = size ud_chains ->
  size kn = size (ud_rest s) ->
  ud_agree_full s (ud_kG s kn (ud_merge s pk.1 kn xs Z))
    (ud_kR s pk.1 kn Z xs) pk.
Proof.
move=> hs hxs hZ hkn.
have hz : size (zip xs Z) = size ud_chains by rewrite size_zip hxs hZ minnn.
have hE : size (ud_merge s pk.1 kn xs Z) = size ud_chains.
{ by rewrite /ud_merge /unzip1 size_map size_perm hz. }
have hm := ud_merged_perm s pk.1 kn (zip xs Z).
have e1 : unzip1 (zip xs Z) = xs.
{ exact: unzip1_zip (eq_leq (etrans hxs (esym hZ))). }
have e2 : unzip2 (zip xs Z) = Z.
{ exact: unzip2_zip (eq_leq (etrans hZ (esym hxs))). }
rewrite e1 e2 in hm.
have hm' : ud_merged s pk.1 kn (ud_merge s pk.1 kn xs Z) xs Z := hm.
exact: (ud_agree_tables s pk kn (ud_merge s pk.1 kn xs Z) Z xs hs hE hZ hxs hkn hm').
Qed.

Local Opaque ud_root ud_lookup ud_G.

Definition ud_gen_k0 s pp (keys : shrincs_slh_secret_table) :
    raw_code slh_public_key :=
  #put slh_state_loc := Some (keys, (pp, ud_root s (ud_lookup keys) keys pp)) ;;
  ret (pp, ud_root s (ud_lookup keys) keys pp).

Definition ud_rhs_k s pp ys (keys : shrincs_slh_secret_table) :
    raw_code slh_public_key :=
  #put slh_state_loc := Some (ud_install s keys ys,
    (pp, ud_root s.+1 (ud_lookup (ud_install s keys ys)) (ud_install s keys ys)
      pp)) ;;
  ret (pp, ud_root s.+1 (ud_lookup (ud_install s keys ys))
    (ud_install s keys ys) pp).

Lemma ud_real_tws : (ud_tws_loc shrincs_thf).1 \in domm ud_real_locs.
Proof. by rewrite /ud_real_locs; apply: fhas_in; fmap_solve. Qed.

Lemma ud_inv_real_some s h0 h1 kG kR pk :
  heap_ignore ud_real_locs (h0, h1) ->
  get_heap h0 slh_state_loc = Some (kG, pk) ->
  get_heap h1 slh_state_loc = Some (kR, pk) ->
  ud_agree_full s kG kR pk ->
  ud_inv_real s (h0, h1).
Proof.
move=> hi hl hr hag.
split; first exact: hi.
rewrite /rel_app /=.
rewrite hl hr.
exists kG.
by split.
Qed.

Lemma slh_ud_gen_real s (hlt : s < 256) (hs : s < slh_chain_base.-1) :
  ⊢ ⦃ λ '(s0, s1), ud_inv_real s (s0, s1) ⦄
    slh_ud_gen_body s
  ≈ code_link (slh_ud_red_gen s) (val (ud_G s true))
  ⦃ λ '(x, h0) '(y, h1), x = y /\ ud_inv_real s (h0, h1) ⦄.
Proof.
unfold slh_ud_gen_body, slh_ud_red_gen.
rewrite code_link_getr'.
eapply r_get_remember_lhs => vL.
eapply r_get_remember_rhs => vR.
apply: rpre_hypothesis_rule => h0 h1 [[hinv hl] hr].
have hinv0 := hinv.
case: hinv => hig happ.
rewrite /rel_app /= in happ.
rewrite /rem_lhs /= in hl.
rewrite /rem_rhs /= in hr.
rewrite hl hr in happ.
have hb : (~~ isSome vL) = (~~ isSome vR).
{ move: happ hr; case: vR => [[kR pk]|] happ hr.
  - by case: happ => kG [e _]; rewrite e.
  - by case: happ => e _; rewrite e. }
rewrite code_link_assertD.
apply: r_assertD; first by move=> *; exact: hb.
move=> e0 e1.
case: vR happ hr hb e1 => [[kR pk]|] happ hr hb e1; first by [].
case: happ => e hbd hpo hrv htw.
rewrite code_link_getr'.
have hd : get_heap h0 slh_done_loc = get_heap h1 slh_done_loc.
{ apply: hig.
  by rewrite /ud_real_locs; fmap_solve. }
have hsync : ProvenBy (syncs slh_done_loc)
    (λ '(s0, s1), s0 = h0 /\ s1 = h1).
{ move=> [a0 a1] [/= g0 g1].
  rewrite g0 g1.
  exact: hd. }
eapply rpre_weaken_rule with (pre := λ '(s0, s1), s0 = h0 /\ s1 = h1);
  last by move=> a b hpre; exact: hpre.
eapply (@r_get_vs_get_remember_rhs _ _ _ _ _ _ _ hsync).
move=> done.
case: done.
- apply: r_fail.
- rewrite code_link_assertD.
  apply: r_assertD_same => e'.
  rewrite code_link_bind ud_batch_gen_link.
  eapply (r_get_bind_rhs batch_done_loc false).
  + move=> a0 a1 [[e0' e1'] _].
    by rewrite /= in e1'; rewrite e1'.
  + eapply r_bind_assertD_rhs.
    * move=> a0 a1 _.
      exact: (ud_pin_class s).
    * move=> _.
      eapply (r_get_bind_rhs (ud_pp_loc shrincs_thf) None).
      -- move=> a0 a1 [[e0' e1'] _].
         by rewrite /= in e1'; rewrite e1'.
      -- eapply rhl_assoc_r.
         eapply rhl_assoc_r.
         eapply (@r_scheme_bind (bytes 16) slh_public_key (dBytes 16));
           first exact: sample_bytes_valid.
         move=> pp.
         eapply r_put_bind_rhs with (pre' := ud_loop_pre ud_real_locs [::]).
         ++ move=> a0 a1 [[g0 g1] _].
            rewrite /= in g0 g1.
            rewrite g0 g1.
            split; first (apply: heap_ignore_set_r hig;
              by rewrite /ud_real_locs; apply: fhas_in; fmap_solve).
            split.
            ** by rewrite get_set_heap_neq.
            ** by rewrite get_set_heap_neq.
         ++ rewrite -(ud_hybrid_schedule_def s).
            eapply r_transL;
              first exact: (r_sym_eq _ _ (ud_lhs_keys s pp (ud_gen_k0 s pp))).
            apply: rhl_ret_r.
            eapply rhl_assoc_r.
            have hloop := ud_loop_sampling (slh_wots_position_class s) ud_real_locs
              ud_real_tws (size ud_chains) true pp (ud_queries s) [::]
              (ud_queries_class s) (ud_queries_uniq_pmap s hlt)
              (ud_queries_budget s).
            rewrite (size_queries s) in hloop.
            eapply r_bind.
            ** eapply rpre_weaken_rule; first exact: hloop.
               by move=> a0 a1 hpre.
            ** move=> xs ys.

               apply: rpre_hypothesis_rule => b0 b1 [hp [hsz hy]].
               have hys : ys = ud_ys s pp xs := etrans hy (ud_answers_ys s pp xs).
               have hxs : size xs = size ud_chains := hsz.
               rewrite hys.
               eapply rpre_weaken_rule with (pre := fun '(a0, a1) =>
                 heap_ignore ud_real_locs (a0, a1)); last first.
               { move=> a0 a1 [f0 f1].
                 move: hp => [hi _].
                 rewrite /= in f0 f1.
                 rewrite f0 f1.
                 exact: hi. }
               eapply r_put2_bind_rhs with (pre' := fun '(a0, a1) =>
                 heap_ignore ud_real_locs (a0, a1)).
               --- move=> a0 a1 hi.
                   apply: heap_ignore_set_r; first by rewrite /ud_real_locs;
                     apply: fhas_in; fmap_solve.
                   apply: heap_ignore_set_r; first by rewrite /ud_real_locs;
                     apply: fhas_in; fmap_solve.
                   exact: hi.
               --- apply: rhl_ret_r.
                   rewrite code_link_bind.
                   rewrite (code_link_scheme _ _ _ _
                     (slh_sample_keys_valid emptym [interface] (ud_hybrid_schedule s))).
                   eapply r_transR;
                     first exact: (r_sym_eq _ _ (ud_split_keys_bind s
                       (fun keys => code_link (ud_rhs_k s pp (ud_ys s pp xs) keys)
                         (val (ud_G s true))))).
                   eapply r_bind;
                     first exact: (r_sample_seq_size
                       (λ '(a0, a1), heap_ignore ud_real_locs (a0, a1))
                       (size (ud_rest s))).
                   move=> kn kn'.
                   apply: rpre_hypothesis_rule => c0 c1 [ekn [hkn hig2]].
                   subst kn'.
                   eapply r_bind.
                   { eapply rpre_weaken_rule;
                       first exact: (r_sample_seq_size
                         (λ '(a0, a1), heap_ignore ud_real_locs (a0, a1))
                         (size ud_chains)).
                     move=> a0 a1 [f0 f1].
                     rewrite /= in f0 f1.
                     by rewrite f0 f1. }
                   move=> Z Z'.
                   apply: rpre_hypothesis_rule => d0 d1 [eZ [hZ hig3]].
                   subst Z'.
                   rewrite /ud_gen_k0 /ud_rhs_k code_link_putr'.
                   eapply rpre_weaken_rule with
                     (pre := λ '(s0, s1), s0 = d0 /\ s1 = d1);
                     last by move=> a b hpre; exact: hpre.
                   eapply r_put_vs_put with
                     (pre := λ '(s0, s1), s0 = d0 /\ s1 = d1).
                   apply: r_ret => g0 g1 hI.
                   have hag := ud_agree_real s
                     (pp, ud_root s (ud_lookup (ud_kG s kn (ud_merge s pp kn xs Z)))
                       (ud_kG s kn (ud_merge s pp kn xs Z)) pp)
                     kn xs Z hs hxs hZ hkn.
                   case: (hag) => hs' hK hag'.
                   have hroot := @ud_root_agree_state s pp
                     (ud_kG s kn (ud_merge s pp kn xs Z))
                     (ud_kR s pp kn Z xs) hs' hK hag'.
                   move: hI; rewrite /set_lhs /set_rhs /=.
                   move=> [s1' [[s0' [hpre f0]] f1]].
                   case: hpre => hp0 hp1.
                   split.
                   +++ exact: (f_equal (pair pp) (esym hroot)).
                   +++ apply: (ud_inv_real_some s g0 g1
                         (ud_kG s kn (ud_merge s pp kn xs Z))
                         (ud_kR s pp kn Z xs)
                         (pp, ud_root s
                           (ud_lookup (ud_kG s kn (ud_merge s pp kn xs Z)))
                           (ud_kG s kn (ud_merge s pp kn xs Z)) pp)).
                       *** rewrite f0 f1.
                           apply: heap_ignore_set_l;
                             first by rewrite /ud_real_locs; apply: fhas_in; fmap_solve.
                           apply: heap_ignore_set_r;
                             first by rewrite /ud_real_locs; apply: fhas_in; fmap_solve.
                           rewrite hp0 hp1.
                           exact: hig3.
                       *** rewrite f0.
                           exact: get_set_heap_eq.
                       *** rewrite f1 get_set_heap_eq.
                           by rewrite hroot.
                       *** exact: hag.
Unshelve.
all: exact: (nat : choiceType).
Qed.
