(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.fxmss.bound.post_prf

    The stateful suffix for any valid terminal-forwarding adversary. The two
    PRF replacements belong to the caller. Digest filtering and reprogramming
    are charged once, followed by one canonical leaf telescope. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.stateful_rom.
From mathcomp Require Import reals distr realsum.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params games instance bound.canonical bound.leaf repro.games repro.hop
  digest.games tree.classify tree.hop leaf.known_message leaf.context
  leaf.endpoints leaf.uniform leaf.prepared leaf.chain_tcr.reduction
  leaf.chain_pre.reduction security.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

(** A collision at a signed position is contained in the broader preassigned
    filter whenever the signed digest is the table entry at that position.
    The randomizer-table side condition is kept explicit. The quantitative
    comparison below charges the whole table, including unused positions. *)
Lemma shrincs_fxmss_signed_digest_filter
    (sd : shrincs_fxmss_digest_table)
    (rt : chMap (shrincs_fxmss_coord × shrincs_fxmss_bytes) (bytes 16))
    a bm r md :
  getm sd a = Some md -> getm rt (a, bm) != Some r ->
  ~~ ((md \in codomm sd) && (getm rt (a, bm) != Some r)) = false.
Proof.
move=> hs hr.
have hm : md \in codomm sd by apply/codommP; exists a.
by rewrite hm hr.
Qed.

(** Keep the commuted implementation order explicit: reprogramming, then
    eager/lazy alignment and the preassigned-digest filter. This is a distance
    bound between the endpoints, not an equality of collision events. *)
Lemma shrincs_fxmss_digest_reprogram_distance Q (A : nom_package)
    (VA : ValidPackage (loc A) I_forge A_export A) :
  Adv (G_forge_randomized shrincs_fxmss_sha256 Q true)
    (G_digest_filtered shrincs_fxmss_sha256 Q true) A <=
    (shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R) +
    (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
      ((2 ^ 128)%nat)%:R.
Proof.
pose B := mkpackage (loc A) A VA.
have eB : as_nom B = A by apply: eq_nom_package; reflexivity.
have hr := repro_hop_sha256_bound Q true B.
rewrite eB in hr.
rewrite addrC.
eapply le_trans; first exact: (Adv_triangle
  (G2 := G_forge_reprogrammed shrincs_fxmss_sha256 Q true)).
apply: lerD; first exact: hr.
exact: shrincs_fxmss_bound_digest Q A VA.
Qed.

(** The same endpoint comparison on real-side success, with no ideal defect
    and no second reprogramming charge. *)
Lemma shrincs_fxmss_digest_reprogram_comparison Q (A : nom_package)
    (VA : ValidPackage (loc A) I_forge A_export A)
    (hA : shrincs_fxmss_terminal A) :
  Pr' (A ∘ G_forge_randomized shrincs_fxmss_sha256 Q true)%sep true <=
    (shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R) +
    (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
      ((2 ^ 128)%nat)%:R +
    Pr' (A ∘ G_digest_filtered shrincs_fxmss_sha256 Q true)%sep true.
Proof.
rewrite -(shrincs_fxmss_terminal_single_leg Q A _ hA).
eapply le_trans; first exact: (Adv_triangle
  (G2 := G_digest_filtered shrincs_fxmss_sha256 Q true)).
rewrite (shrincs_fxmss_terminal_single_leg Q A _ hA).
apply: lerD; last exact: lexx.
exact: shrincs_fxmss_digest_reprogram_distance Q A VA.
Qed.

Definition shrincs_fxmss_primitive_cost Q (A : nom_package) : R :=
    AdvOf (fxmss_grind_game (2 ^ 64)) (security.R_grind Q A) +
    \sum_(0 <= s < 14)
      AdvOf (SMUD_game shrincs_thf wots_c_hash_class (2 ^ 69))
        (security.R_ud Q s A) +
    AdvOf (SMTCR_game shrincs_thf wots_c_hash_class r_chain_tcr_budget)
      (security.R_chain_tcr Q A) +
    AdvOf (SMPRE_game shrincs_thf wots_c_hash_class (2 ^ 69))
      (security.R_chain_pre Q A) +
    AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
      (security.R_compress Q A) +
    AdvOf (fxmss_tree_game (shrincs_fxmss_leaf_capacity Q - 1))
      (security.R_tree Q A) +
    AdvOf (fxmss_tcrx_game (2 * shrincs_fxmss_leaf_capacity Q - 1))
      (security.R_paired Q A).

Lemma shrincs_fxmss_filtered_bound Q (A : nom_package)
    (VA : ValidPackage (loc A) I_forge A_export A)
    (hA : shrincs_fxmss_terminal A) :
  Pr' (A ∘ G_digest_filtered shrincs_fxmss_sha256 Q true)%sep true <=
    shrincs_fxmss_primitive_cost Q A.
Proof.
rewrite -(shrincs_fxmss_terminal_single_leg Q A _ hA).
pose B := mkpackage (loc A) A VA.
have eB : as_nom B = A by apply: eq_nom_package; reflexivity.
have ht := tree_sha256_advantage Q B.
rewrite eB in ht.
eapply le_trans; first exact: (Adv_triangle
  (G2 := G_tree_free shrincs_fxmss_sha256 Q true)).
eapply le_trans.
{ apply: lerD.
  - (* Tree collisions account for the first hop; paired forgeries remain. *)
    rewrite (Adv_perfect_l (grind_hop_eq shrincs_fxmss_sha256 Q true)) ht.
    exact: lexx.
  - exact: shrincs_fxmss_bound_paired Q A VA. }
eapply le_trans.
{ apply: lerD; first exact: lexx.
  apply: lerD; first exact: lexx.
  exact: shrincs_fxmss_terminal_leaf_refinement Q A VA hA. }
rewrite /shrincs_fxmss_leaf_residual
  (leaf_ctx_outer_endpoint Q A VA) add0r (leaf_ctx_middle_grindE Q A VA).
have hc := prepared_leaf_terminal_chain_costs Q A VA hA.
rewrite shrincs_fxmss_pre_budget_eq in hc.
rewrite /shrincs_fxmss_primitive_cost /security.R_grind /security.R_compress
  /security.R_tree /security.R_paired /security.R_chain_tcr /security.R_chain_pre.
rewrite /leaf_ctx_middle_grind.
(* Reassociate only the scalar costs, leaving games and reductions folded. *)
have hsum (g u t e c h x z : R) : z <= t + e ->
    h + (x + ((g + (c + z)) + u)) <= g + u + t + e + c + h + x.
{ move=> hz.
  have he : g + u + t + e + c + h + x =
      h + (x + ((g + (c + (t + e))) + u)) by ring.
  rewrite he.
  repeat (apply: lerD; first exact: lexx).
  exact: lerD (lerD (lexx _) (lerD (lexx _) hz)) (lexx _). }
exact: hsum hc.
Qed.

Lemma shrincs_fxmss_post_prf_bound Q (A : nom_package)
    (VA : ValidPackage (loc A) I_forge A_export A)
    (hA : shrincs_fxmss_terminal A) :
  Pr' (A ∘ G_forge_randomized shrincs_fxmss_sha256 Q true)%sep true <=
    (shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R) +
    (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
      ((2 ^ 128)%nat)%:R +
    shrincs_fxmss_primitive_cost Q A.
Proof.
eapply le_trans; first exact: shrincs_fxmss_digest_reprogram_comparison Q A VA hA.
apply: lerD; first exact: lexx.
exact: shrincs_fxmss_filtered_bound Q A VA hA.
Qed.

Corollary shrincs_fxmss_prefix_post_prf_bound Q LA c vc :
  let A := shrincs_fxmss_internal_forger LA c vc in
  Pr' (A ∘ G_forge_randomized shrincs_fxmss_sha256 Q true)%sep true <=
    (shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R) +
    (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
      ((2 ^ 128)%nat)%:R +
    shrincs_fxmss_primitive_cost Q A.
Proof.
apply: shrincs_fxmss_post_prf_bound.
exact: shrincs_fxmss_internal_forger_terminal.
Qed.
