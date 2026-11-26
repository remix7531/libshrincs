(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.theorem

    The public reductions of the full-SHRINCS security bound and the bound
    itself. Each reduction is the router of its path composed with the
    internal hop reduction, so that [A ∘ shrincs_R_x] is the hop of the
    routed forger. [shrincs_full_secure] expands [shrincs_composition_bound]:
    the stateful primitive cost term by term as in [fxmss_secure], and the
    stateless term along the ladder [slh_real_split], whose WOTS case is
    bounded by [slh_wots_branch_canonical]. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  games.static_batch games.static_pre_batch.
From mathcomp Require Import reals distr.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params instance security
  bound.post_prf prf.reduction tree.reduction paired.reduction
  leaf.known_message_game leaf.known_message leaf.context leaf.uniform
  leaf.grind.reduction leaf.compress.reduction leaf.chain_tcr.reduction
  leaf.chain_pre.reduction.
From Shrincs.internal.ssprove.slh Require Import params games wots.pk_hop
  fors.sim_reduction fors.forger_form fors.cover fors.branch fors.branch_accept
  fors.roots_hop fors.leaf_hop fors.tree_hop_ok fors.filtered_pr
  fors.ideal_filtered fors.sim_data fors.real_split ud.games ud.base ud.wf ud.reduction ud.final
  ud.pre ud.ptcr ud.pwit ud.pfresh ud.gen_ideal ud.wots_branch.
From Shrincs.internal.ssprove.slh.sampling Require Import filter hop.
From Shrincs.internal.ssprove.shrincs Require Import
  prf.schedule prf.reduction router.stateless router.stateful security.

Import PackageNotation Num.Theory Order.POrderTheory GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

(* ------------------------------------------------------------------ *)
(** ** The stateful hop reductions *)

Definition shrincs_R_sf_grind hedged q_s q_h : nom_package :=
  (shrincs_R_stateful hedged q_s q_h ∘ R_known_message
    (shrincs_fxmss_resources_of q_s q_h) ∘ known_message_coll_filter ∘
    leaf.grind.reduction.R_grind)%sep.

Definition shrincs_R_sf_ud hedged q_s q_h s : nom_package :=
  (shrincs_R_stateful hedged q_s q_h ∘
    R_leaf_roots (shrincs_fxmss_resources_of q_s q_h) true ∘
    R_leaf_prepared_ud s)%sep.

Definition shrincs_R_sf_chain_tcr hedged q_s q_h : nom_package :=
  (shrincs_R_stateful hedged q_s q_h ∘ R_known_message
    (shrincs_fxmss_resources_of q_s q_h) ∘ known_message_coll_filter ∘
    leaf.chain_tcr.reduction.R_chain_tcr)%sep.

Definition shrincs_R_sf_chain_pre hedged q_s q_h : nom_package :=
  (shrincs_R_stateful hedged q_s q_h ∘ R_known_message
    (shrincs_fxmss_resources_of q_s q_h) ∘ known_message_coll_filter ∘
    leaf.chain_pre.reduction.R_chain_pre)%sep.

Definition shrincs_R_sf_compress hedged q_s q_h : nom_package :=
  (shrincs_R_stateful hedged q_s q_h ∘ R_known_message
    (shrincs_fxmss_resources_of q_s q_h) ∘ known_message_coll_filter ∘
    leaf.compress.reduction.R_compress)%sep.

Definition shrincs_R_sf_tree hedged q_s q_h : nom_package :=
  (shrincs_R_stateful hedged q_s q_h ∘
    tree.reduction.R_tree shrincs_fxmss_sha256
      (shrincs_fxmss_resources_of q_s q_h))%sep.

Definition shrincs_R_sf_paired hedged q_s q_h : nom_package :=
  (shrincs_R_stateful hedged q_s q_h ∘
    paired.reduction.R_paired shrincs_fxmss_sha256
      (shrincs_fxmss_resources_of q_s q_h))%sep.

(* ------------------------------------------------------------------ *)
(** ** The stateless hop reductions *)

Definition shrincs_R_sl_compress hedged q_s q_h : nom_package :=
  (shrincs_R_stateless hedged q_s q_h ∘
    R_slh_tcr pk_hop pk_hop_ok hedged q_s slh_k0)%sep.

Definition shrincs_R_sl_tree hedged q_s q_h : nom_package :=
  (shrincs_R_stateless hedged q_s q_h ∘
    R_slh_tcr slh_tree_hop slh_tree_hop_ok hedged q_s
      (slh_hybrid pk_hop slh_k0 false))%sep.

Definition shrincs_R_fors_roots hedged q_s q_h : nom_package :=
  (shrincs_R_stateless hedged q_s q_h ∘
    R_slh_tcr slh_fors_roots_hop slh_fors_roots_hop_ok hedged q_s
      (slh_k2 slh_k1))%sep.

Definition shrincs_R_fors_leaf_tcr hedged q_s q_h : nom_package :=
  (shrincs_R_stateless hedged q_s q_h ∘
    R_slh_tcr slh_fors_leaf_hop slh_fors_leaf_hop_ok hedged q_s
      (slh_k3 slh_k1))%sep.

Definition shrincs_R_itsr hedged q_s q_h : nom_package :=
  (shrincs_R_stateless hedged q_s q_h ∘
    slh_itsr_reduction (slh_accept slh_k_fors) hedged q_s)%sep.

(** The two OpenPRE reductions of the FORS leaf secrets run the code of the
    routed forger, the canonical forger [slh_routed_forger_eq] of the
    stateless endpoint. The DSPR experiment takes its [(target, guess)] pair
    from the adversary's own final result, which a reduction linked below
    the forger cannot return. Both reductions use the forger as a black box:
    its code is only linked with the stateless simulation. *)
Definition shrincs_R_fors_dspr hedged q_s q_h (LA : Locations)
    (c : raw_code (shrincs_message × shrincs_signature))
    (vc : ValidCode LA (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c) :=
  slh_R_fors_dspr hedged q_s (slh_routed_locs hedged q_s q_h LA c vc)
    (slh_routed_code hedged q_s q_h LA c vc)
    (slh_routed_valid hedged q_s q_h LA c vc).

Definition shrincs_R_fors_open_tcr hedged q_s q_h (LA : Locations)
    (c : raw_code (shrincs_message × shrincs_signature))
    (vc : ValidCode LA (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c) :=
  slh_R_fors_open_tcr hedged q_s (slh_routed_locs hedged q_s q_h LA c vc)
    (slh_routed_code hedged q_s q_h LA c vc)
    (slh_routed_valid hedged q_s q_h LA c vc).

(** The stateless WOTS+TW reductions: the 15 legs of the hybrid ladder, the
    final hop, the chain collision hop and the preimage hop. *)
Definition shrincs_R_sl_ud hedged q_s q_h s : nom_package :=
  (shrincs_R_stateless hedged q_s q_h ∘
    R_slh_ud hedged q_s s slh_wf_view_filter ∘
    R_batch_ud shrincs_thf ud_pin (ud_queries s))%sep.

Definition shrincs_R_sl_ud_final hedged q_s q_h : nom_package :=
  (shrincs_R_stateless hedged q_s q_h ∘
    R_slh_final hedged q_s slh_wf_view_filter ∘
    R_batch_ud shrincs_thf ud_pin ud_fqueries)%sep.

Definition shrincs_R_sl_chain_pre hedged q_s q_h : nom_package :=
  (shrincs_R_stateless hedged q_s q_h ∘
    R_slh_pre pcand hedged q_s slh_wots_K1 ∘
    R_batch_pre shrincs_thf ud_pin ud_fqueries)%sep.

Definition shrincs_R_sl_chain_tcr hedged q_s q_h : nom_package :=
  (shrincs_R_stateless hedged q_s q_h ∘
    R_slh_ptcr ptcr_hop ptcr_hop_ok hedged q_s slh_wots_K2)%sep.

(* ------------------------------------------------------------------ *)
(** ** The caps of the stateless hops as public closed expressions *)

Lemma slh_fors_leaf_hop_p : hop_p slh_fors_leaf_hop = slh_fors_secret_count.
Proof. by rewrite slh_fors_secret_count_eq. Qed.

Lemma slh_fors_roots_hop_p : hop_p slh_fors_roots_hop = (2 ^ 45)%nat.
Proof.
change (hop_p slh_fors_roots_hop) with slh_fors_instance_count.
rewrite slh_fors_instance_count_eq -expnD.
have e : (36 + slh_xmss_height)%nat = 45%nat := erefl.
by rewrite e.
Qed.

Lemma slh_tree_hop_p : hop_p slh_tree_hop = (2 ^ 46 * 10 * 2 * 2 ^ 13)%nat.
Proof. reflexivity. Qed.

Lemma slh_ud_leg_cap : size ud_chains = (slh_wots_count * 35)%nat.
Proof. by rewrite size_ud_chains_val. Qed.

Lemma slh_ud_chain_cap : ud_fcap = (slh_wots_count * 35 * 15)%nat.
Proof. by rewrite /ud_fcap size_ud_chains_val. Qed.

(** The shared PRF budget as a closed expression of public names. The
    counts are unfolded, never reduced. *)
Lemma shrincs_prf_budget_eq : shrincs_prf_budget =
  (2 ^ 64 * wots_c_chain_count +
     (slh_wots_count * 35 + slh_fors_secret_count))%nat.
Proof. by rewrite /shrincs_prf_budget /slh_wots_count /slh_fors_secret_count. Qed.

(** A forgery in the WOTS case of the classifier recovers honest chain ends
    from a forged message. *)
Lemma slh_wots_case_entry keys pk cm sg :
  slh_and slh_k1 slh_wots_case keys pk cm sg ->
  slh_view_K slh_wf_view_filter keys pk cm sg.
Proof.
rewrite /slh_and => /andP [_ h].
apply: slh_wf_entry.
move: h.
rewrite /slh_wots_case.
by case: (Shrincs.internal.ssprove.slh.hypertree.forgery.shrincs_slh_forgery_case
  keys pk cm sg) => [[]|].
Qed.

(** The order of the stateless terms in the public bound. *)
Lemma shrincs_sl_combine (R : numDomainType)
    (P0 Pw Pv a6 a4 a5 a7 it ds op tcr pre fin sm : R) :
  P0 <= a6 + (a4 + (Pw + (a5 + (a7 + (it + (ds + op)))))) ->
  Pw <= Pv -> Pv <= tcr + pre + fin + sm ->
  P0 <= it + sm + fin + tcr + pre + a7 + a4 + a5 + a6 + op + ds.
Proof.
move=> h hw hv.
apply: (le_trans h).
have hW : Pw <= tcr + pre + fin + sm := le_trans hw hv.
apply: le_trans (lerD (lexx a6) (lerD (lexx a4) (lerD hW (lexx _)))) _.
pose f i := nth 0 [:: a6; a4; tcr; pre; fin; sm; a5; a7; it; ds; op] i.
have e1 : a6 + (a4 + (tcr + pre + fin + sm + (a5 + (a7 + (it + (ds + op)))))) =
    \sum_(i <- [:: 0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10]%nat) f i.
{ by rewrite !big_cons big_nil /f /= addr0 -!addrA. }
have e2 : it + sm + fin + tcr + pre + a7 + a4 + a5 + a6 + op + ds =
    \sum_(i <- [:: 8; 5; 4; 2; 3; 7; 1; 6; 0; 10; 9]%nat) f i.
{ by rewrite !big_cons big_nil /f /= addr0 -!addrA. }
rewrite e1 e2 (perm_big [:: 8; 5; 4; 2; 3; 7; 1; 6; 0; 10; 9]%nat) //.
Qed.

Arguments shrincs_sl_combine {R P0 Pw Pv a6 a4 a5 a7 it ds op tcr pre fin sm}.

(* ------------------------------------------------------------------ *)
(** ** The stateless terms *)

(** A public stateless reduction run by the forger is the slh-level reduction
    run by the canonical form of the routed forger. *)
Lemma shrincs_routed_link hedged q_s q_h LA c vc (G0 G1 R : nom_package) :
  Adv G0 G1
    (shrincs_forger hedged LA c vc ∘ (shrincs_R_stateless hedged q_s q_h ∘ R)) =
  Adv G0 G1
    (slh_canonical_forger (slh_routed_locs hedged q_s q_h LA c vc)
       (slh_routed_code hedged q_s q_h LA c vc)
       (slh_routed_valid hedged q_s q_h LA c vc) ∘ R).
Proof.
have eA : as_nom (shrincs_forger hedged LA c vc) =
    as_nom (shrincs_forger false LA c vc)
  by apply: eq_nom_package; reflexivity.
have e := slh_routed_forger_eq hedged q_s q_h LA c vc.
rewrite /slh_routed_forger in e.
by rewrite sep_link_assoc eA e.
Qed.

(** The stateless term is the success of the routed forger against the
    filtered endpoint that accepts every forgery. *)
Lemma shrincs_stateless_canonical hedged q_s q_h LA c vc :
  AdvOf (slh_ideal_eucma_game hedged q_s)
    (shrincs_forger hedged LA c vc ∘ shrincs_R_stateless hedged q_s q_h) =
  Pr' (slh_canonical_forger (slh_routed_locs hedged q_s q_h LA c vc)
         (slh_routed_code hedged q_s q_h LA c vc)
         (slh_routed_valid hedged q_s q_h LA c vc) ∘
       slh_filtered_game hedged q_s slh_k0) true.
Proof.
have eA : as_nom (shrincs_forger hedged LA c vc) =
    as_nom (shrincs_forger false LA c vc)
  by apply: eq_nom_package; reflexivity.
have e := slh_routed_forger_eq hedged q_s q_h LA c vc.
rewrite /slh_routed_forger in e.
rewrite eA e slh_advantage_success.
exact: slh_ideal_filtered_pr.
Qed.

(* Unfolding a hop package or a game would expose caps such as [2 ^ 45]. *)
Local Opaque ud_chains slh_wots_count expn shrincs_forger shrincs_R_stateless
  slh_canonical_forger slh_filtered_game R_slh_tcr slh_itsr_reduction
  R_slh_ud R_slh_final R_slh_pre R_slh_ptcr R_batch_ud R_batch_pre
  SMTCR_game SMUD_game SMPRE_game shrincs_itsr_game slh_ideal_eucma_game
  slh_R_fors_dspr slh_R_fors_open_tcr shrincs_fors_dspr_game.

Lemma shrincs_routed_link2 hedged q_s q_h LA c vc (G0 G1 U B : nom_package) :
  Adv G0 G1 (shrincs_forger hedged LA c vc ∘
    (shrincs_R_stateless hedged q_s q_h ∘ (U ∘ B))) =
  Adv G0 G1
    ((slh_canonical_forger (slh_routed_locs hedged q_s q_h LA c vc)
       (slh_routed_code hedged q_s q_h LA c vc)
       (slh_routed_valid hedged q_s q_h LA c vc) ∘ U) ∘ B).
Proof. by rewrite shrincs_routed_link sep_link_assoc. Qed.

Lemma slh_ptcr_hop_p : ph_p ptcr_hop = ud_fcap.
Proof. reflexivity. Qed.

(** The stateless term of [shrincs_composition_bound]: the ladder of the
    routed forger, each hop once, with the public caps. *)
Lemma shrincs_stateless_terms hedged q_s q_h LA c vc :
  let A := shrincs_forger hedged LA c vc in
  AdvOf (slh_ideal_eucma_game hedged q_s) (A ∘ shrincs_R_stateless hedged q_s q_h)
  <= AdvOf (shrincs_itsr_game q_s) (A ∘ shrincs_R_itsr hedged q_s q_h)
   + \sum_(0 <= s < 15)
       AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s)
                (slh_wots_count * 35)%nat)
         (A ∘ shrincs_R_sl_ud hedged q_s q_h s)
   + AdvOf (SMUD_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_sl_ud_final hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_sl_chain_tcr hedged q_s q_h)
   + AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_sl_chain_pre hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class slh_fors_secret_count)
       (A ∘ shrincs_R_fors_leaf_tcr hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf slh_tree_class
              (2 ^ 46 * 10 * 2 * 2 ^ 13)%nat)
       (A ∘ shrincs_R_sl_tree hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf slh_fors_roots_class (2 ^ 45)%nat)
       (A ∘ shrincs_R_fors_roots hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf slh_wots_pk_class slh_wots_count)
       (A ∘ shrincs_R_sl_compress hedged q_s q_h)
   + 3 * AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class slh_fors_secret_count)
       (shrincs_R_fors_open_tcr hedged q_s q_h LA c vc)
   + dspr.AdvOf (shrincs_fors_dspr_game slh_fors_secret_count)
       (shrincs_R_fors_dspr hedged q_s q_h LA c vc).
Proof.
cbv zeta.
have eqle (x y : R) : x = y -> x <= y by move=> ->.
eapply le_trans;
  first exact: (eqle _ _ (shrincs_stateless_canonical hedged q_s q_h LA c vc)).
set L' := slh_routed_locs hedged q_s q_h LA c vc.
set c' := slh_routed_code hedged q_s q_h LA c vc.
set vc' := slh_routed_valid hedged q_s q_h LA c vc.
have hr := slh_real_split hedged q_s L' c' vc'.
have hw := slh_filtered_mono hedged q_s L' c' vc'
  (slh_view_K slh_wf_view_filter) (slh_and slh_k1 slh_wots_case)
  slh_wots_case_entry.
have hb := slh_wots_branch_canonical hedged q_s L' c' vc'.
eapply le_trans; first exact: (shrincs_sl_combine hr hw hb).
have link G0 G1 R := esym (shrincs_routed_link hedged q_s q_h LA c vc G0 G1 R).
have link2 G0 G1 U B :=
  esym (shrincs_routed_link2 hedged q_s q_h LA c vc G0 G1 U B).
(* The FORS openings and the DSPR term are the slh-level reductions. *)
apply: lerD; first apply: lerD; last exact: lexx.
2: exact: lexx.
(* compression *)
apply: lerD; last first.
{ rewrite /shrincs_R_sl_compress.
  exact: eqle _ _ (link _ _ _). }
(* FORS roots *)
apply: lerD; last first.
{ rewrite slh_fors_roots_hop_p /shrincs_R_fors_roots.
  exact: eqle _ _ (link _ _ _). }
(* hypertree *)
apply: lerD; last first.
{ rewrite slh_tree_hop_p /shrincs_R_sl_tree.
  exact: eqle _ _ (link _ _ _). }
(* FORS leaves *)
apply: lerD; last first.
{ rewrite slh_fors_leaf_hop_p /shrincs_R_fors_leaf_tcr.
  exact: eqle _ _ (link _ _ _). }
(* chain preimage *)
apply: lerD; last first.
{ rewrite slh_ud_chain_cap /shrincs_R_sl_chain_pre.
  exact: eqle _ _ (link2 _ _ _ _). }
(* chain collision *)
apply: lerD; last first.
{ rewrite slh_ptcr_hop_p slh_ud_chain_cap /shrincs_R_sl_chain_tcr.
  exact: eqle _ _ (link _ _ _). }
(* final undetectability hop *)
apply: lerD; last first.
{ rewrite slh_ud_chain_cap /shrincs_R_sl_ud_final.
  exact: eqle _ _ (link2 _ _ _ _). }
apply: lerD.
{ rewrite /shrincs_R_itsr.
  exact: eqle _ _ (link _ _ _). }
(* the fifteen legs *)
rewrite slh_ud_leg_cap.
apply: eqle; apply: eq_big_nat => s _.
rewrite /shrincs_R_sl_ud.
exact: link2.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The stateful terms *)

Lemma shrincs_sf_ud_budget : (2 ^ 64 * wots_c_chain_count = 2 ^ 69)%nat.
Proof.
change (2 ^ 64 * 2 ^ 5 = 2 ^ (64 + 5))%nat.
by rewrite expnD.
Qed.

Lemma shrincs_sf_paired_budget : (2 * 2 ^ 64 = 2 ^ 65)%nat.
Proof.
change (2 ^ 1 * 2 ^ 64 = 2 ^ (1 + 64))%nat.
by rewrite expnD.
Qed.

(** The stateful primitive cost of [shrincs_composition_bound], term by term
    as in [fxmss_secure], with each reduction behind the stateful router. *)
Lemma shrincs_stateful_terms hedged q_s q_h LA c vc :
  let A := shrincs_forger hedged LA c vc in
  shrincs_fxmss_primitive_cost (shrincs_fxmss_resources_of q_s q_h)
    (A ∘ shrincs_R_stateful hedged q_s q_h)
  <= AdvOf (fxmss_grind_game (2 ^ 64))
       (A ∘ shrincs_R_sf_grind hedged q_s q_h)
   + \sum_(0 <= s < wots_c_w.-2)
       AdvOf (SMUD_game shrincs_thf wots_c_hash_class
                (2 ^ 64 * wots_c_chain_count))
         (A ∘ shrincs_R_sf_ud hedged q_s q_h s)
   + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class
              (2 ^ 64 * (wots_c_chain_count * wots_c_w)))
       (A ∘ shrincs_R_sf_chain_tcr hedged q_s q_h)
   + AdvOf (SMPRE_game shrincs_thf wots_c_hash_class
              (2 ^ 64 * wots_c_chain_count))
       (A ∘ shrincs_R_sf_chain_pre hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
       (A ∘ shrincs_R_sf_compress hedged q_s q_h)
   + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
       (A ∘ shrincs_R_sf_tree hedged q_s q_h)
   + AdvOf (fxmss_tcrx_game (2 ^ 65 - 1))
       (A ∘ shrincs_R_sf_paired hedged q_s q_h).
Proof.
cbv zeta.
have adv_le (G0 G1 C E R : nom_package) :
    Adv G0 G1 ((C ∘ E) ∘ R) <= Adv G0 G1 (C ∘ E ∘ R).
{ have he : Adv G0 G1 (C ∘ E ∘ R) = Adv G0 G1 ((C ∘ E) ∘ R)
    by rewrite sep_link_assoc.
  rewrite -{1}he.
  exact: lexx. }
rewrite /shrincs_fxmss_primitive_cost.
set A := shrincs_forger hedged LA c vc.
set Q := shrincs_fxmss_resources_of q_s q_h.
set D := shrincs_R_stateful hedged q_s q_h.
apply: lerD; last first.
{ rewrite /shrincs_fxmss_leaf_capacity shrincs_sf_paired_budget
    /security.R_paired /shrincs_R_sf_paired -/D -/Q.
  exact: adv_le. }
apply: lerD; last first.
{ rewrite /shrincs_fxmss_leaf_capacity /security.R_tree /shrincs_R_sf_tree
    -/D -/Q.
  exact: adv_le. }
apply: lerD; last first.
{ rewrite /security.R_compress /shrincs_R_sf_compress -/D -/Q.
  exact: adv_le. }
apply: lerD; last first.
{ rewrite -shrincs_sf_ud_budget /security.R_chain_pre
    /shrincs_R_sf_chain_pre -/D -/Q.
  exact: adv_le. }
apply: lerD; last first.
{ have htcr : r_chain_tcr_budget =
      (2 ^ 64 * (wots_c_chain_count * wots_c_w))%nat by reflexivity.
  rewrite htcr /security.R_chain_tcr /shrincs_R_sf_chain_tcr -/D -/Q.
  exact: adv_le. }
apply: lerD.
{ rewrite /security.R_grind /shrincs_R_sf_grind -/D -/Q.
  exact: adv_le. }
apply: ler_sum_nat => s _.
rewrite -shrincs_sf_ud_budget /security.R_ud /shrincs_R_sf_ud -/D -/Q.
exact: adv_le.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The full bound *)

Lemma shrincs_full_regroup (V : zmodType)
    (p m co re g u t pr k tr pa i s1 f t2 p2 l tr2 ro c2 op ds : V) :
  p + m + (co + re + (g + u + t + pr + k + tr + pa)) +
    (i + s1 + f + t2 + p2 + l + tr2 + ro + c2 + op + ds) =
  p + m + co + re + g + u + t + pr + k + tr + pa + i + s1 + f + t2 + p2 + l +
    tr2 + ro + c2 + op + ds.
Proof. by rewrite -!addrA. Qed.

(** Each shared PRF, digest, stateful and stateless cost is charged once. *)
Theorem shrincs_full_secure hedged q_s q_h LA c vc :
  let A := shrincs_forger hedged LA c vc in
  AdvOf (shrincs_eucma_game hedged q_s q_h) A
  <= AdvOf (prf.PRF_game shrincs_khf_prf
              (2 ^ 64 * wots_c_chain_count +
                 (slh_wots_count * 35 + slh_fors_secret_count))%nat)
       (A ∘ shrincs_R_prf hedged q_s q_h true)
   + AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
       (A ∘ shrincs_R_prf_msg hedged q_s q_h true)
   + ((2 ^ 64)%nat)%:R * ((q_h + 1)%:R / ((2 ^ 256)%nat)%:R)
   + (q_h + q_s + 1)%:R / ((2 ^ 128)%nat)%:R
   + AdvOf (fxmss_grind_game (2 ^ 64))
       (A ∘ shrincs_R_sf_grind hedged q_s q_h)
   + \sum_(0 <= s < wots_c_w.-2)
       AdvOf (SMUD_game shrincs_thf wots_c_hash_class
                (2 ^ 64 * wots_c_chain_count))
         (A ∘ shrincs_R_sf_ud hedged q_s q_h s)
   + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class
              (2 ^ 64 * (wots_c_chain_count * wots_c_w)))
       (A ∘ shrincs_R_sf_chain_tcr hedged q_s q_h)
   + AdvOf (SMPRE_game shrincs_thf wots_c_hash_class
              (2 ^ 64 * wots_c_chain_count))
       (A ∘ shrincs_R_sf_chain_pre hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
       (A ∘ shrincs_R_sf_compress hedged q_s q_h)
   + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
       (A ∘ shrincs_R_sf_tree hedged q_s q_h)
   + AdvOf (fxmss_tcrx_game (2 ^ 65 - 1))
       (A ∘ shrincs_R_sf_paired hedged q_s q_h)
   + AdvOf (shrincs_itsr_game q_s) (A ∘ shrincs_R_itsr hedged q_s q_h)
   + \sum_(0 <= s < 15)
       AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s)
                (slh_wots_count * 35)%nat)
         (A ∘ shrincs_R_sl_ud hedged q_s q_h s)
   + AdvOf (SMUD_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_sl_ud_final hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_sl_chain_tcr hedged q_s q_h)
   + AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_sl_chain_pre hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class slh_fors_secret_count)
       (A ∘ shrincs_R_fors_leaf_tcr hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf slh_tree_class
              (2 ^ 46 * 10 * 2 * 2 ^ 13)%nat)
       (A ∘ shrincs_R_sl_tree hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf slh_fors_roots_class (2 ^ 45)%nat)
       (A ∘ shrincs_R_fors_roots hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf slh_wots_pk_class slh_wots_count)
       (A ∘ shrincs_R_sl_compress hedged q_s q_h)
   + 3 * AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class slh_fors_secret_count)
       (shrincs_R_fors_open_tcr hedged q_s q_h LA c vc)
   + dspr.AdvOf (shrincs_fors_dspr_game slh_fors_secret_count)
       (shrincs_R_fors_dspr hedged q_s q_h LA c vc).
Proof.
cbv zeta.
have h := shrincs_composition_bound hedged q_s q_h LA c vc.
have hf := shrincs_stateful_terms hedged q_s q_h LA c vc.
have hs := shrincs_stateless_terms hedged q_s q_h LA c vc.
cbv zeta in h.
rewrite shrincs_prf_budget_eq in h.
cbv zeta in hf.
cbv zeta in hs.
eapply le_trans; first exact: h.
eapply le_trans.
{ apply: lerD; last exact: hs.
  apply: lerD; first exact: lexx.
  apply: lerD; first exact: lexx.
  exact: hf. }
have eqle (x y : R) : x = y -> x <= y by move=> ->.
exact: (eqle _ _ (shrincs_full_regroup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
Qed.
