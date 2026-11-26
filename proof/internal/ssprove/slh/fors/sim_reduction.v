(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_reduction

    The adversary of the OpenPRE game that the forger of the stateless
    endpoint yields: the forger runs against the simulation, and the
    reduction picks the first leaf its forgery reveals that no signature
    opened, with the secret the forgery reveals there. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.open_pre games.open_pre_average
  games.open_pre_events games.open_pre_defer games.open_pre_run
  games.open_pre_bound games.open_pre_bridge games.tcr_run games.dspr.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss bridge.model games bridge.table
  fors.coverage fors.cover fors.sim_keys fors.sim_data fors.sim_sign
  fors.sim_sample fors.sim fors.sim_inv fors.sim_gen fors.sim_open
  sampling.th_form fors.leaf_hop fors.classes fors.sim_sign_rel fors.parse
  fors.itsr fors.sim_link model.fors model.hypertree model.signature
  hypertree.forgery bridge.digest bridge.digits bridge.verify instance
  fors.cover_hop fors.sim_final fors.sim_bound fors.forger_form.
From extructures Require Import fperm.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_wots_sched slh_fors_sched slh_fors_ts slh_secret_schedule
  slh_fors_instance_count expn.

(** The renaming that separates the forger from the endpoint, the
    simulation and the game. *)
Definition fors_pi (LA : Locations) : {fperm atom} :=
  fresh (((slh_cover_locations : Locations), (sim_locations : Locations)),
    (open_pre.locations sim_T : Locations)) LA.

Lemma fors_pi_separate LA :
  fseparate (fors_pi LA ∙ LA : Locations) slh_cover_locations /\
  fseparate (fors_pi LA ∙ LA : Locations) sim_locations /\
  fseparate (fors_pi LA ∙ LA : Locations) (open_pre.locations sim_T).
Proof.
have hdis : disj (((slh_cover_locations : Locations),
    (sim_locations : Locations)), (open_pre.locations sim_T : Locations))
    (fors_pi LA ∙ LA) := fresh_disjoint.
rewrite /disj supp_prod supp_prod !fdisjointUl in hdis.
case/andP: hdis => /andP [hd1 hd2] hd3.
split; last split.
- rewrite fseparate_disj /disj fdisjoint_sym.
  exact: hd1.
- rewrite fseparate_disj /disj fdisjoint_sym.
  exact: hd2.
- rewrite fseparate_disj /disj fdisjoint_sym.
  exact: hd3.
Qed.

Definition fors_locations (LA : Locations) : Locations :=
  unionm (fors_pi LA ∙ LA : Locations) sim_locations.

Definition fors_code hedged q_s (LA : Locations)
    (c : raw_code (slh_message × slh_signature)) :
    raw_code ('nat × dspr.node) :=
  cand ← code_link (fors_pi LA ∙ c) (slh_sim hedged q_s) ;;
  fors_pick_code cand.

Lemma fors_code_valid hedged q_s LA c
    (vc : ValidCode LA slh_prefix c) :
  ValidCode (fors_locations LA) (open_pre.I_prefix sim_T)
    (fors_code hedged q_s LA c).
Proof.
have hsep : fseparate (fors_pi LA ∙ LA : Locations) sim_locations
  := (fors_pi_separate LA).2.1.
have vc' : ValidCode (fors_pi LA ∙ LA : Locations) slh_prefix (fors_pi LA ∙ c)
  := mcode_valid (f := fors_pi LA) vc.
have hsubA : fsubmap (fors_pi LA ∙ LA : Locations) (fors_locations LA)
  by rewrite /fors_locations; exact: fsubmapUl.
have hsubS : fsubmap sim_locations (fors_locations LA)
  by rewrite /fors_locations; exact: fsubmapUr _ _ (fseparate_compat _ _ hsep).
rewrite /fors_code.
apply: valid_bind.
- apply: (valid_code_link_pt _ _ slh_prefix (open_pre.I_prefix sim_T)).
  + exact: (valid_injectLocations _ _ _ _ hsubA vc').
  + move=> o a ho.
    exact: (valid_injectLocations _ _ _ _ hsubS
      (valid_resolve _ _ _ _ _ _ (pack_valid (slh_sim hedged q_s)) ho)).
- move=> cand.
  have hp : fsubmap [fmap sim_state_loc; slh_itsr_log_loc]
      (fors_locations LA).
  { apply: fsubmap_trans hsubS.
    rewrite /sim_locations; fmap_solve. }
  apply: (valid_injectLocations _ _ _ _ hp).
  apply: (valid_injectMap _ (fsub0map _)).
  exact: fors_pick_code_valid.
Qed.

(** The two reductions of the FORS leaf secrets, built from the forger. *)
Definition slh_R_fors_dspr hedged q_s (LA : Locations)
    (c : raw_code (slh_message × slh_signature))
    (vc : ValidCode LA slh_prefix c) :=
  open_pre_dspr.reduction sim_T slh_fors_leaf_class sim_p slh_fors_ts
    (fors_locations LA) (fors_code hedged q_s LA c)
    (fors_code_valid hedged q_s LA c vc).

Definition slh_R_fors_open_tcr hedged q_s (LA : Locations)
    (c : raw_code (slh_message × slh_signature))
    (vc : ValidCode LA slh_prefix c) :=
  open_pre_tcr.reduction sim_T shrincs_fors_dspr_encode slh_fors_leaf_class
    sim_p slh_fors_ts (fors_locations LA) (fors_code hedged q_s LA c)
    (fors_code_valid hedged q_s LA c vc).

#[local] Open Scope ring_scope.

Theorem fors_open_pre_bound (acc : slh_acc_fn) (hacc : slh_acc_honest acc)
    hedged q_s (LA : Locations) (c : raw_code (slh_message × slh_signature))
    (vc : ValidCode LA slh_prefix c) :
  Pr' (slh_canonical_forger LA c vc ∘
    slh_cover_game acc hedged q_s (fun a w => a && ~~ w))%sep true <=
  dspr.AdvOf (fun b => dspr.DSPR_game sim_T shrincs_fors_dspr_encode
      slh_fors_leaf_class sim_p b)
    (slh_R_fors_dspr hedged q_s LA c vc) +
  3 * AdvOf (smtcr.SMTCR_game sim_T slh_fors_leaf_class sim_p)
    (slh_R_fors_open_tcr hedged q_s LA c vc).
Proof.
have [hcov [hsim hop]] := fors_pi_separate LA.
set pi := fors_pi LA.
have hsimU : fseparate (pi ∙ LA : Locations)
    (unionm sim_locations (open_pre.locations sim_T))
  := fseparateUr _ _ _ hsim hop.
have vc' : ValidCode (pi ∙ LA) slh_prefix (pi ∙ c) := mcode_valid (f := pi) vc.
have hd : disj (pi ∙ (slh_canonical_forger LA c vc : nom_package))
    (slh_cover_game acc hedged q_s (fun a w => a && ~~ w) : nom_package).
{ rewrite -fseparate_disj.
  exact: hcov. }
rewrite (slh_canonical_pr LA c vc _ pi hd) slh_measure_link.
have hb : (cand ← code_link (pi ∙ c)
    (slh_cover_game acc hedged q_s (fun a w => a && ~~ w)) ;;
  resolve (slh_cover_game acc hedged q_s (fun a w => a && ~~ w))
    (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) cand) =
  (cand ← code_link (pi ∙ c)
    (slh_cover_game acc hedged q_s (fun a w => a && ~~ w)) ;;
   slh_cover_check_body acc (fun a w => a && ~~ w) cand).
{ congr (bind _ _).
  apply: boolp.funext => x.
  by rewrite /slh_cover_game /resolve /= coerce_kleisliE. }
rewrite hb.
apply: Order.POrderTheory.le_trans
  (fors_cover_le acc hacc hedged q_s (pi ∙ LA : Locations) (pi ∙ c) vc'
    hcov hsimU) _.
rewrite -(fors_open_prob hedged q_s (pi ∙ c)).
have hsimop : fseparate sim_locations (open_pre.locations sim_T).
{ rewrite /sim_locations /open_pre.locations.
  by fmap_solve. }
have hsepF : fseparate (fors_locations LA) (open_pre.locations sim_T)
  := fseparateUl _ _ _ hop hsimop.
have hdF : disj (1%fperm ∙ (open_pre.canonical_forger sim_T
      (fors_locations LA) (fors_code hedged q_s LA c)
      (fors_code_valid hedged q_s LA c vc) : nom_package))
    (open_pre.G_open_pre sim_T shrincs_fors_dspr_encode slh_fors_leaf_class
      sim_p slh_fors_ts true : nom_package).
{ rewrite rename_id -fseparate_disj.
  exact: hsepF. }
have hcan := canon_probability sim_T shrincs_fors_dspr_encode
  slh_fors_leaf_class sim_p slh_fors_ts (fors_locations LA)
  (fors_code hedged q_s LA c) (fors_code_valid hedged q_s LA c vc) true
  1%fperm hdF.
rewrite rename_id in hcan.
rewrite -hcan.
rewrite -(open_pre.canonical_advantage sim_T shrincs_fors_dspr_encode
  slh_fors_leaf_class sim_p slh_fors_ts (fors_locations LA)
  (fors_code hedged q_s LA c) (fors_code_valid hedged q_s LA c vc)).
exact: (open_pre_bound sim_T shrincs_fors_dspr_encode slh_fors_leaf_class
  sim_p slh_fors_ts shrincs_fors_dspr_encode_inj (fors_locations LA)
  (fors_code hedged q_s LA c) (fors_code_valid hedged q_s LA c vc)).
Qed.
