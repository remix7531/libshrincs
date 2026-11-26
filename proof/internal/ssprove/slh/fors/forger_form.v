(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.forger_form

    The routed forger [A ∘ shrincs_R_stateless] is a canonical forger of the
    stateless endpoint: its prefix code reaches the endpoint only through
    GEN and SIGN, and its terminal CHECK is the one the reduction adds. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core
  games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params games bridge.model
  bridge.table.
From Shrincs.internal.ssprove.lib Require Import toolkit.sample_seq.
From Shrincs.internal.ssprove.slh.sampling Require Import filter.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.sampling
  router.stateless.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(** Linking valid code with a package whose handlers for the called
    operations are valid. *)
Lemma valid_code_link_pt A L Im Ir (v : raw_code A) (p : raw_package) :
  ValidCode L Im v ->
  (forall o a, fhas Im o -> ValidCode L Ir (resolve p o a)) ->
  ValidCode L Ir (code_link v p).
Proof.
move=> hv hp.
induction hv.
all: try solve [constructor; auto].
apply valid_bind; auto.
Qed.

Lemma slh_stateless_prefix_valid hedged q_s q_h (o : opsig) :
  fhas (path_rom.I_EUCMA_prefix (shrincs_rom_scheme false)) o ->
  forall a, ValidCode shrincs_prf_locations slh_prefix
    (resolve (shrincs_R_stateless hedged q_s q_h) o a).
Proof.
move=> ho a.
fmap_invert ho; [ rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE;
  unfold shrincs_stateless_gen_body, shrincs_prf_sample_table;
  ssprove_valid; exact: sample_seq_valid
| rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE;
  unfold shrincs_stateless_sign_body, shrincs_prf_sign_body,
    path_rom.optional_lookup, shrincs_prf_randomizer, path_rom.shared_lookup;
  ssprove_valid
| rewrite /shrincs_R_stateless /resolve /=;
  unfold coerce_kleisli; rewrite -lock; cbv beta;
  unfold path_rom.hash_body, path_rom.shared_lookup, coerce_code;
  ssprove_valid ].
all: match goal with
  |- ValidCode _ _ (odflt _ (omap _ ?e)) => case: e => [?|] /=; ssprove_valid
  end.
Qed.

Lemma slh_stateless_candidate_valid candidate :
  ValidCode shrincs_prf_locations slh_prefix
    (shrincs_stateless_candidate_body candidate).
Proof.
unfold shrincs_stateless_candidate_body, shrincs_prf_check_body.
ssprove_valid.
unfold path_rom.optional_lookup, path_rom.shared_lookup.
ssprove_valid.
all: match goal with
  |- ValidCode _ _ (odflt _ (omap _ ?e)) => case: e => [?|] /=; ssprove_valid
  end.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The routed forger of the stateless endpoint

    The SHRINCS forger [A] composed with the stateless router [R] is the
    canonical forger of the stateless endpoint whose locations, code and
    validity are the following. The router is renamed apart from the forger
    by [fresh], so that the composition has the locations of both. *)

Section Routed.
Context (hedged : bool) (q_s q_h : nat) (L : Locations)
  (c : raw_code (shrincs_message × shrincs_signature))
  (vc : ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme false)) c).

Definition slh_routed_forger : nom_package :=
  (shrincs_forger false L c vc ∘ shrincs_R_stateless hedged q_s q_h)%sep.

(** The renaming that moves the router apart from the forger. *)
Definition slh_routed_perm :=
  fresh (shrincs_forger false L c vc : nom_package)
    (shrincs_R_stateless hedged q_s q_h : nom_package).

Definition slh_routed_router : raw_package :=
  val (move (shrincs_forger false L c vc : nom_package)
    (shrincs_R_stateless hedged q_s q_h : nom_package) : nom_package).

(** The locations of the routed forger. *)
Definition slh_routed_locs : Locations := loc slh_routed_forger.

(** Its code: the forger code run against the renamed router, then the
    renamed candidate body of the reduction (CHECK is called only here). *)
Definition slh_routed_code : raw_code (slh_message × slh_signature) :=
  cand ← code_link c slh_routed_router ;;
  slh_routed_perm ∙ shrincs_stateless_candidate_body cand.

Lemma slh_routed_valid : ValidCode slh_routed_locs slh_prefix slh_routed_code.
Proof.
pose A := (shrincs_forger false L c vc : nom_package).
pose R := (shrincs_R_stateless hedged q_s q_h : nom_package).
have hd : disj A (move A R : nom_package) := fresh_disjoint.
have hcomp := disj_loc_fcompat hd.
have hLA : slh_routed_locs = unionm (loc A) (loc (move A R : nom_package)) by
  rewrite /slh_routed_locs /slh_routed_forger sep_linkE.
have hsubA : fsubmap L slh_routed_locs by rewrite hLA; exact: fsubmapUl.
have hsubR : fsubmap (loc (move A R : nom_package)) slh_routed_locs by
  rewrite hLA; exact: fsubmapUr.
have hlocR : fsubmap (slh_routed_perm ∙ shrincs_prf_locations : Locations)
    slh_routed_locs := hsubR.
apply: valid_bind.
- apply: (valid_code_link_pt _ _
    (path_rom.I_EUCMA_prefix (shrincs_rom_scheme false))).
  + exact: valid_injectLocations hsubA vc.
  + move=> o a ho.
    have h1 := slh_stateless_prefix_valid hedged q_s q_h o ho a.
    have h2 := @mcode_valid _ slh_prefix _ slh_routed_perm _ h1.
    rewrite rename_resolve in h2.
    exact: valid_injectLocations hlocR h2.
- move=> cand.
  have h2 := @mcode_valid _ slh_prefix _ slh_routed_perm _
    (slh_stateless_candidate_valid cand).
  exact: valid_injectLocations hlocR h2.
Qed.

(** The routed forger is the canonical forger of this code. *)
Theorem slh_routed_forger_eq :
  slh_routed_forger =
  (slh_canonical_forger slh_routed_locs slh_routed_code slh_routed_valid :
    nom_package).
Proof.
have e1 : code_link (path_rom.measure (shrincs_rom_scheme false) c)
    slh_routed_router = slh_measure slh_routed_code.
{ rewrite /path_rom.measure /slh_routed_code /slh_measure code_link_bind
    bind_assoc.
  apply: bind_cong; first reflexivity.
  apply: boolp.funext => cand.
  cbn [code_link].
  rewrite bind_ret.
  have hr := shrincs_stateless_resolve_forge hedged q_s q_h cand.
  have hr' : resolve slh_routed_router
      (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) cand =
    slh_routed_perm ∙ resolve
      (val (shrincs_R_stateless hedged q_s q_h : nom_package))
      (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) cand
    by rewrite /slh_routed_router rename_resolve.
  rewrite hr' hr.
  by rewrite terminal_measure_rename. }
rewrite /slh_routed_forger.
apply: eq_nom_package.
- by [].
- rewrite sep_linkE /=.
  apply/eq_fmap => o.
  rewrite /link mapmE !setmE emptymE.
  case: (o == 0) => //=.
  rewrite -e1.
  reflexivity.
Qed.

(** The success of the routed forger against any game of the stateless
    interface is the success of its canonical forger. *)
Corollary slh_routed_pr (G : nom_package) (b : bool) :
  Pr' (slh_routed_forger ∘ G)%sep b =
  Pr' ((slh_canonical_forger slh_routed_locs slh_routed_code
    slh_routed_valid : nom_package) ∘ G)%sep b.
Proof. by rewrite slh_routed_forger_eq. Qed.

End Routed.

(** The routed forger, in the existential form of the canonical forger. *)
Theorem slh_stateless_forger_form hedged q_s q_h L c vc :
  exists LA c' (vc' : ValidCode LA slh_prefix c'),
    ((shrincs_forger false L c vc ∘ shrincs_R_stateless hedged q_s q_h)%sep
      : nom_package) = slh_canonical_forger LA c' vc'.
Proof.
exists (slh_routed_locs hedged q_s q_h L c vc),
  (slh_routed_code hedged q_s q_h L c vc),
  (slh_routed_valid hedged q_s q_h L c vc).
exact: slh_routed_forger_eq.
Qed.
