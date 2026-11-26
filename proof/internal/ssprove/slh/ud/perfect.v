(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.perfect

    The reduction of a UD leg linked with the ideal batch game is the
    hybrid [s+1] endpoint. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.static_batch.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model bridge.table
  games wots.classes wots.schedule sampling.rhl_eq ud.model ud.games ud.tables
  ud.disjoint ud.loop ud.core ud.static ud.reduction ud.resolve ud.gen_ideal.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  ud_hybrid_schedule ud_block sample_seq keys_stack dBytes ud_root ud_lookup
  slh_ud_game R_slh_ud ud_G slh_ud_gen_body slh_ud_red_gen.

Lemma ud_inv_put (l : Location) (v : l) :
  l.1 \notin [:: 3100; 1100; 64; 66; 65] ->
  put_pre_cond l v ud_inv.
Proof.
move=> hl.
rewrite /ud_inv.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
apply: put_pre_cond_rel_app.
exact: hl.
Qed.

Lemma ud_inv_initial : ud_inv (empty_heap, empty_heap).
Proof.
rewrite /ud_inv.
split.
- by move=> l hl.
- change (ud_rel None false None false [::]).
  cbv delta [ud_rel].
  by split.
Qed.

Lemma ud_sign_stable s hedged q_s cm :
  code_stable ud_inv (slh_ud_sign_body s hedged q_s cm).
Proof.
rewrite /slh_ud_sign_body /slh_ud_sign_rest.
simpl.
split.
- apply: ud_inv_get; rewrite /ud_service_locs /batch_ud_locs; fmap_solve.
- move=> sto.
  case: sto => [st|]; last by [].
  simpl.
  split; first (apply: ud_inv_get; rewrite /ud_service_locs /batch_ud_locs; fmap_solve).
  move=> done.
  case: done; first by [].
  simpl.
  split; first (apply: ud_inv_get; rewrite /ud_service_locs /batch_ud_locs; fmap_solve).
  move=> count.
  case: (count < q_s); last by [].
  simpl.
  split; first (apply: ud_inv_put; done).
  split; first (apply: ud_inv_get; rewrite /ud_service_locs /batch_ud_locs; fmap_solve).
  move=> log.
  split; first (apply: ud_inv_put; done).
  case: (slh_message_valid cm); last by [].
  apply: code_stable_bind.
  + case: hedged.
    * apply: (code_stable_valid emptym).
      -- by move=> l /fhas_empty.
      -- by move=> l v /fhas_empty.
    * by [].
  + move=> random.
    split; first (apply: ud_inv_get; rewrite /ud_service_locs /batch_ud_locs; fmap_solve).
    move=> table.
    case: (table _) => [R|]; first by [].
    apply: code_stable_bind.
    * simpl.
      do 16 move=> ?.
      split; first (apply: ud_inv_put; done).
      by [].
    * by [].
Qed.

Lemma ud_check_stable s V candidate :
  code_stable ud_inv (slh_ud_check s V candidate).
Proof.
rewrite /slh_ud_check /slh_ud_check_rest.
simpl.
split; first (apply: ud_inv_get; rewrite /ud_service_locs /batch_ud_locs; fmap_solve).
move=> sto.
case: sto => [st|]; last by [].
simpl.
split; first (apply: ud_inv_get; rewrite /ud_service_locs /batch_ud_locs; fmap_solve).
move=> done.
case: done; first by [].
simpl.
split; first (apply: ud_inv_get; rewrite /ud_service_locs /batch_ud_locs; fmap_solve).
move=> log.
split; first (apply: ud_inv_put; done).
by [].
Qed.

Lemma ud_sign_sim s hedged q_s V cm (G : raw_package) :
  ⊢ ⦃ λ '(s0, s1), ud_inv (s0, s1) ⦄
    resolve (slh_ud_game hedged q_s s.+1 V)
      (slh_SIGN, (slh_message, 'option slh_signature)) cm
    ≈ code_link (resolve (R_slh_ud hedged q_s s V)
        (slh_SIGN, (slh_message, 'option slh_signature)) cm) G
  ⦃ λ '(x, s0) '(y, s1), x = y /\ ud_inv (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_sign hedged q_s s.+1 V cm)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c => code_link c G)
  (R_slh_ud_sign hedged q_s s V cm))).
have hv : ValidCode slh_locations [interface]
    (slh_ud_sign_body s.+1 hedged q_s cm).
{ rewrite /slh_ud_sign_body /slh_ud_sign_rest /slh_randomizer.
  ssprove_valid. }
rewrite (code_link_scheme _ _ _ _ hv).
apply: r_code_stable.
exact: ud_sign_stable.
Qed.

Lemma ud_check_sim s hedged q_s V c (G : raw_package) :
  ⊢ ⦃ λ '(s0, s1), ud_inv (s0, s1) ⦄
    resolve (slh_ud_game hedged q_s s.+1 V)
      (slh_CHECK, (slh_message × slh_signature, 'bool)) c
    ≈ code_link (resolve (R_slh_ud hedged q_s s V)
        (slh_CHECK, (slh_message × slh_signature, 'bool)) c) G
  ⦃ λ '(x, s0) '(y, s1), x = y /\ ud_inv (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_check hedged q_s s.+1 V c)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c' => code_link c' G)
  (R_slh_ud_check hedged q_s s V c))).
have hv : ValidCode slh_locations [interface] (slh_ud_check s.+1 V c).
{ rewrite /slh_ud_check /slh_ud_check_rest.
  ssprove_valid. }
rewrite (code_link_scheme _ _ _ _ hv).
apply: r_code_stable.
exact: ud_check_stable.
Qed.

Lemma ud_gen_sim s hedged q_s V (hlt : s < 256) :
  ⊢ ⦃ λ '(s0, s1), ud_inv (s0, s1) ⦄
    resolve (slh_ud_game hedged q_s s.+1 V)
      (slh_GEN, ('unit, slh_public_key)) tt
    ≈ code_link (resolve (R_slh_ud hedged q_s s V)
        (slh_GEN, ('unit, slh_public_key)) tt) (val (ud_G s false))
  ⦃ λ '(x, s0) '(y, s1), x = y /\ ud_inv (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_gen hedged q_s s.+1 V)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c => code_link c (val (ud_G s false)))
  (R_slh_ud_gen hedged q_s s V))).
eapply rpre_weaken_rule; first exact: (slh_ud_gen_ideal s hlt).
by move=> a b hpre.
Qed.

Lemma R_slh_ud_perfect_ideal hedged q_s s V (hlt : s < 256) :
  perfect slh_interface (slh_ud_game hedged q_s s.+1 V)
    (R_slh_ud hedged q_s s V ∘ ud_G s false).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ ud_inv).
- cbv beta delta [ud_inv].
  ssprove_invariant.
  cbv beta delta [ud_rel].
  by [].
move=> id S T x hin.
rewrite resolve_link.
rewrite /slh_interface in hin.
fmap_invert hin.
- case: x.
  exact: (ud_gen_sim s hedged q_s V hlt).
- exact: (ud_sign_sim s hedged q_s V x (val (ud_G s false))).
- exact: (ud_check_sim s hedged q_s V x (val (ud_G s false))).
Qed.
