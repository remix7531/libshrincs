(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.perfect_real

    The reduction of a UD leg linked with the real batch game is the hybrid
    [s] endpoint. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.static_batch.
From mathcomp Require Import reals.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model bridge.table
  games wots.classes wots.schedule sampling.rhl_eq ud.model ud.games ud.tables
  ud.disjoint ud.loop ud.core ud.static ud.reduction ud.resolve ud.gen_ideal
  ud.real_inv ud.gen_real ud.perfect.

Import PackageNotation.
Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  ud_hybrid_schedule ud_block sample_seq keys_stack dBytes ud_root ud_lookup
  slh_ud_game R_slh_ud ud_G slh_ud_gen_body slh_ud_red_gen.

Lemma ud_gen_real_sim s hedged q_s V (hlt : s < 256)
    (hs : s < slh_chain_base.-1) :
  ⊢ ⦃ λ '(s0, s1), ud_inv_real s (s0, s1) ⦄
    resolve (slh_ud_game hedged q_s s V)
      (slh_GEN, ('unit, slh_public_key)) tt
    ≈ code_link (resolve (R_slh_ud hedged q_s s V)
        (slh_GEN, ('unit, slh_public_key)) tt) (val (ud_G s true))
  ⦃ λ '(x, s0) '(y, s1), x = y /\ ud_inv_real s (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_gen hedged q_s s V)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c => code_link c (val (ud_G s true)))
  (R_slh_ud_gen hedged q_s s V))).
exact: (slh_ud_gen_real s hlt hs).
Qed.

Lemma R_slh_ud_perfect_real hedged q_s s V (hlt : s < 256)
    (hs : s < slh_chain_base.-1) :
  perfect slh_interface (slh_ud_game hedged q_s s V)
    (R_slh_ud hedged q_s s V ∘ ud_G s true).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (ud_inv_real s)).
- cbv beta delta [ud_inv_real].
  ssprove_invariant.
  cbv beta delta [ud_rel_real].
  by [].
move=> id S T x hin.
rewrite resolve_link.
rewrite /slh_interface in hin.
fmap_invert hin.
- case: x.
  exact: (ud_gen_real_sim s hedged q_s V hlt hs).
- exact: (ud_sign_real_sim s hedged q_s V x (val (ud_G s true))).
- exact: (ud_check_real_sim s hedged q_s V x (val (ud_G s true))).
Qed.

Local Transparent ud_G.

Lemma slh_ud_advantage hedged q_s s V (hlt : s < 256)
    (hs : s < slh_chain_base.-1) (A : adversary slh_interface) :
  Adv (slh_ud_game hedged q_s s V) (slh_ud_game hedged q_s s.+1 V) A =
  AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s) (size ud_chains))
    ((A ∘ R_slh_ud hedged q_s s V) ∘ R_batch_ud shrincs_thf ud_pin (ud_queries s)).
Proof.
rewrite (Adv_perfect_l (R_slh_ud_perfect_real hedged q_s s V hlt hs)).
rewrite (Adv_perfect_r (R_slh_ud_perfect_ideal hedged q_s s V hlt)).
rewrite Adv_reduction.
rewrite (Adv_perfect_l (R_batch_ud_real shrincs_thf (slh_wots_position_class s)
  (size ud_chains) ud_pin (ud_queries s))).
rewrite (Adv_perfect_r (R_batch_ud_ideal shrincs_thf (slh_wots_position_class s)
  (size ud_chains) ud_pin (ud_queries s))).
rewrite Adv_reduction.
reflexivity.
Qed.

(** The ladder of [n] legs between the baseline and hybrid [n]. *)
Lemma slh_ud_ladder hedged q_s V (A : adversary slh_interface) n :
  n <= slh_chain_base.-1 ->
  (Adv (slh_ud_game hedged q_s 0 V) (slh_ud_game hedged q_s n V) A
   <= \sum_(0 <= s < n)
        AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s) (size ud_chains))
          ((A ∘ R_slh_ud hedged q_s s V)
            ∘ R_batch_ud shrincs_thf ud_pin (ud_queries s)))%R.
Proof.
elim: n => [|n ih] hn.
- by rewrite Adv_same big_geq.
- have hn' : n <= slh_chain_base.-1 := ltnW hn.
  have hs : n < slh_chain_base.-1 := hn.
  have h15 : (slh_chain_base.-1 <= 256)%nat := isT.
  have hlt : (n < 256)%nat := leq_trans hs h15.
  eapply le_trans;
    first exact: (Adv_triangle (G2 := slh_ud_game hedged q_s n V)).
  rewrite big_nat_recr //=.
  apply: lerD.
  + exact: ih hn'.
  + by rewrite (slh_ud_advantage hedged q_s n V hlt hs A).
Qed.
