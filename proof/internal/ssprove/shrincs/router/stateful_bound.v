(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** The full stateful-route comparison and its post-PRF bound. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  toolkit.sample_seq toolkit.relational_rules chain.ud.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.fxmss Require Import params games instance
  bridge.model bridge.adapter bound.canonical bound.post_prf prf.inputs prf.schedule prf.sampling
  shape scheme leaf.known_message.
From Shrincs.internal.ssprove.slh Require Import params model.xmss bridge.table.
From Shrincs.internal.ssprove.shrincs Require Import prf.inputs prf.schedule
  prf.sampling prf.substitution prf.model prf.message prf.experiment router.split
  router.stateful router.stateful_sim guard.router_stateful.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_stateful_abort_couple (A B : choice_type)
  (pre : precond) (post : postcond A B) (c0 : raw_code A) (c1 : raw_code B) :
  (forall s0 s1, pre (s0,s1) -> Pr_code c0 s0 = Pr_code fail s0) ->
  (forall s0 s1, pre (s0,s1) -> Pr_code c1 s1 = Pr_code fail s1) ->
  ⊢ ⦃ pre ⦄ c0 ≈ c1 ⦃ post ⦄.
Proof.
move=> h0 h1.
eapply r_pr_code_rhs; first exact h1.
apply: rsymmetry.
eapply r_pr_code_rhs.
- move=> s1 s0 hp. exact: h0 hp.
- exact: r_fail.
Qed.

Lemma shrincs_stateful_sim_invariant :
  Invariant shrincs_prf_locations
    (unionm shrincs_stateful_locations shrincs_fxmss_locs) shrincs_stateful_sim_inv.
Proof.
split; last exact: shrincs_stateful_sim_initial.
move=> s0 s1; split.
- move=> [hi hv] l h0 h1.
  apply: hi.
  by rewrite /shrincs_stateful_sim_private domm_union in_fsetU negb_or h0 h1.
- move=> hv l v h0 h1.
  apply: (shrincs_stateful_sim_inv_put l v _ s0 s1 hv).
  by rewrite /shrincs_stateful_sim_private domm_union in_fsetU negb_or h0 h1.
Qed.

Lemma shrincs_stateful_extend (T : choice_type) (finished : bool)
  (c0 c1 : raw_code T) :
  (⊢ ⦃ fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_live (s0,s1) ⦄ c0 ≈ c1
   ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\
     (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      (if finished then shrincs_stateful_sim_done (s0,s1)
       else shrincs_stateful_sim_live (s0,s1))) ⦄) ->
  (forall h, get_heap h path_rom.ps_done_loc = true ->
    Pr_code c0 h = Pr_code fail h) ->
  (forall h, get_heap h shrincs_stateful_done_loc = true ->
    Pr_code c1 h = Pr_code fail h) ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateful_sim_inv (s0,s1) ⦄ c0 ≈ c1
    ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\ shrincs_stateful_sim_inv (s0,s1) ⦄.
Proof.
move=> hc h0 h1.
apply rpre_hypothesis_rule => s0 s1 [hi [hl|hd]].
- eapply rpre_weaken_rule.
  + eapply rpost_weaken_rule; first exact hc.
    move=> [v0 t0] [v1 t1] [he [hh hv]].
    split; first exact he.
    split; first exact hh.
    destruct finished; [right|left]; exact hv.
  + by move=> t0 t1 [/= -> ->].
- rewrite /shrincs_stateful_sim_done /shrincs_stateful_sim_flags /rel_app /get_side in hd.
  cbn [fst snd] in hd.
  eapply shrincs_stateful_abort_couple.
  + move=> t0 t1 [/= -> _]. exact: h0 (proj1 hd).
  + move=> t0 t1 [_ /= ->]. exact: h1 (proj1 (proj2 hd)).
Qed.

Lemma shrincs_stateful_route_perfect hedged q_s q_h :
  perfect shrincs_prf_interface
    (shrincs_post_prf_route_game hedged q_s q_h false true)
    (shrincs_R_stateful hedged q_s q_h ∘
      G_forge_randomized shrincs_fxmss_sha256
        (shrincs_fxmss_resources_of q_s q_h) true).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ shrincs_stateful_sim_inv).
- change (Invariant shrincs_prf_locations
    (unionm shrincs_stateful_locations shrincs_fxmss_locs) shrincs_stateful_sim_inv).
exact: shrincs_stateful_sim_invariant.
- move=> id S T arg has.
fmap_invert has.
+ rewrite resolve_link shrincs_route_resolve_gen.
have hr : resolve (shrincs_R_stateful hedged q_s q_h)
      (mkopsig path_rom.GEN shrincs_setup (bytes 48)) arg =
      shrincs_stateful_gen_body arg.
{ by rewrite /shrincs_R_stateful /resolve /= coerce_kleisliE.
} rewrite hr.
apply: (shrincs_stateful_extend _ false).
* exact: shrincs_stateful_gen_couple.
* move=> h hd.
rewrite /shrincs_prf_gen_body.
case: (shrincs_setup_valid arg); last reflexivity.
rewrite Pr_code_get.
case: (get_heap h shrincs_prf_st_loc) => [st|]; first reflexivity.
cbn [isSome negb assertD].
by rewrite Pr_code_get hd.
 * exact: shrincs_stateful_gen_after_forge.
+ rewrite resolve_link shrincs_route_resolve_sign.
have hr : resolve (shrincs_R_stateful hedged q_s q_h)
      (mkopsig path_rom.SIGN (shrincs_message × 'bool) ('option shrincs_signature)) arg =
      shrincs_stateful_sign_body hedged q_s arg.
{ by rewrite /shrincs_R_stateful /resolve /= coerce_kleisliE.
} rewrite hr.
apply: (shrincs_stateful_extend _ false).
* exact: shrincs_stateful_sign_couple.
* move=> h hd.
rewrite /shrincs_prf_sign_body Pr_code_get.
case: (get_heap h shrincs_prf_st_loc) => [st|]; last reflexivity.
by rewrite Pr_code_get hd.
* exact: shrincs_stateful_sign_after_forge.
+ rewrite resolve_link shrincs_route_resolve_hash.
have hr : resolve (shrincs_R_stateful hedged q_s q_h)
      (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) arg =
      shrincs_stateful_hash_body q_h arg.
{ by rewrite /shrincs_R_stateful /resolve /= coerce_kleisliE.
} rewrite hr.
apply: (shrincs_stateful_extend _ false).
* exact: shrincs_stateful_hash_couple.
* move=> h hd.
by rewrite /path_rom.hash_body Pr_code_get hd.
* exact: shrincs_stateful_hash_after_forge.
+ rewrite resolve_link shrincs_route_resolve_forge shrincs_stateful_resolve_forge.
apply: (shrincs_stateful_extend _ true).
* exact: shrincs_stateful_forge_couple.
* move=> h hd.
rewrite /shrincs_route_forge_body /shrincs_prf_check_body Pr_code_get.
case: (get_heap h shrincs_prf_st_loc) => [st|].
-- by rewrite Pr_code_get hd /= Pr_code_sample dlet_null_ext Pr_code_fail.
-- by rewrite /= Pr_code_sample dlet_null_ext Pr_code_fail.
* exact: shrincs_stateful_forge_after_forge.
Qed.

Lemma shrincs_stateful_route_probability hedged q_s q_h (A : nom_package)
  (VA : ValidPackage (loc A) shrincs_prf_interface A_export A) :
  Pr' (A ∘ shrincs_post_prf_route_game hedged q_s q_h false true)%sep true =
  Pr' ((A ∘ shrincs_R_stateful hedged q_s q_h) ∘
    G_forge_randomized shrincs_fxmss_sha256
      (shrincs_fxmss_resources_of q_s q_h) true)%sep true.
Proof.
rewrite (@perfect_Pr shrincs_prf_interface
  (shrincs_post_prf_route_game hedged q_s q_h false true)
  (shrincs_R_stateful hedged q_s q_h ∘ G_forge_randomized shrincs_fxmss_sha256
    (shrincs_fxmss_resources_of q_s q_h) true)%sep A VA
  (shrincs_stateful_route_perfect hedged q_s q_h)).
by rewrite sep_link_assoc.
Qed.

Theorem shrincs_stateful_route_bound hedged q_s q_h (A : nom_package)
    (VA : ValidPackage (loc A) shrincs_prf_interface A_export A)
    (hA : terminal_adversary (shrincs_message × shrincs_signature)
      path_rom.FORGE A) :
  let Q := shrincs_fxmss_resources_of q_s q_h in
  let B := (A ∘ shrincs_R_stateful hedged q_s q_h)%sep in
  (Pr' (A ∘ shrincs_post_prf_route_game hedged q_s q_h false true)%sep true <=
    (shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R) +
    (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
      ((2 ^ 128)%nat)%:R +
    shrincs_fxmss_primitive_cost Q B)%R.
Proof.
rewrite (@shrincs_stateful_route_probability hedged q_s q_h A VA).
exact (@shrincs_stateful_suffix_bound hedged q_s q_h A VA hA).
Qed.
