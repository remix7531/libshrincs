(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.split

    The two routes partition the terminal signature by its first byte.
    Filtering follows the complete post-PRF checker, including its terminal
    flag and ROM lookup. All aborts therefore precede both the route filter
    and the experiment bit. The remaining oracles are exactly those of the
    shared post-PRF experiment. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  games.stateful_rom guard.path_rom.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation Num.Theory Order.POrderTheory GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_stateless_route (signature : shrincs_signature) : bool :=
  if signature is indicator :: _ then indicator == uint U8 FXMSS_HEIGHT
  else false.

Definition shrincs_route_forge_body (route bit : bool)
    (candidate : shrincs_message × shrincs_signature) : raw_code 'bool :=
  verdict ← shrincs_prf_check_body candidate ;;
  ret (bit && verdict && (shrincs_stateless_route candidate.2 == route)).

Definition shrincs_post_prf_route_game (hedged : bool) (q_s q_h : nat)
    (route bit : bool) : game shrincs_prf_interface.
Proof.
notypeclasses refine [package shrincs_prf_locations;
  [ path_rom.GEN ] : { shrincs_setup ~> bytes 48 } (sp) {
    shrincs_prf_gen_body shrincs_prf_uniform_keys (ret (zeros 16)) sp };
  [ path_rom.SIGN ] : { shrincs_message × 'bool ~> 'option shrincs_signature } (q) {
    shrincs_prf_sign_body (fun _ => shrincs_prf_randomizer) hedged q_s q };
  [ path_rom.HASH ] : { fxmss_sf_hash_input ~> 'option (bytes 32) } (x) {
    path_rom.hash_body (shrincs_rom_scheme false) q_h x };
  [ path_rom.FORGE ] : { shrincs_message × shrincs_signature ~> 'bool } (c) {
    shrincs_route_forge_body route bit c }
].
ssprove_valid.
all: unfold shrincs_prf_gen_body, shrincs_prf_sign_body,
  shrincs_prf_randomizer, shrincs_route_forge_body,
  shrincs_prf_check_body, path_rom.hash_body, path_rom.optional_lookup,
  path_rom.shared_lookup.
all: ssprove_valid.
exact: shrincs_prf_uniform_keys_valid.
Defined.

Lemma shrincs_route_resolve_forge hedged q_s q_h route bit candidate :
  resolve (shrincs_post_prf_route_game hedged q_s q_h route bit)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate =
  shrincs_route_forge_body route bit candidate.
Proof. by rewrite /shrincs_post_prf_route_game /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_route_resolve_gen hedged q_s q_h route bit sp :
  resolve (shrincs_post_prf_route_game hedged q_s q_h route bit)
    (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp =
  shrincs_prf_gen_body shrincs_prf_uniform_keys (ret (zeros 16)) sp.
Proof. by rewrite /shrincs_post_prf_route_game /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_route_resolve_sign hedged q_s q_h route bit q :
  resolve (shrincs_post_prf_route_game hedged q_s q_h route bit)
    (mkopsig path_rom.SIGN (shrincs_message × 'bool) ('option shrincs_signature)) q =
  shrincs_prf_sign_body (fun _ => shrincs_prf_randomizer) hedged q_s q.
Proof. by rewrite /shrincs_post_prf_route_game /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_route_resolve_hash hedged q_s q_h route bit x :
  resolve (shrincs_post_prf_route_game hedged q_s q_h route bit)
    (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) x =
  path_rom.hash_body (shrincs_rom_scheme false) q_h x.
Proof. by rewrite /shrincs_post_prf_route_game /resolve /= coerce_kleisliE. Qed.

#[local] Open Scope ring_scope.

Lemma shrincs_route_verdict_split (c : raw_code 'bool) (route : bool) h :
  dfst (Pr_code c h) true =
    dfst (Pr_code (b ← c ;; ret (b && (route == false))) h) true +
    dfst (Pr_code (b ← c ;; ret (b && (route == true))) h) true.
Proof.
case: route.
- have -> : (fun b : bool => (ret (b && (true == true)) : raw_code 'bool)) =
      (fun b => ret b).
  { apply functional_extensionality=> b.
    by rewrite eqxx andbT. }
  rewrite bind_ret (sf_bind_zero _ c (fun b => ret (b && (true == false))) h)
    ?add0r //.
  by move=> b h'; rewrite dPr_ret; case: b; rewrite dunit1E.
- have -> : (fun b : bool => (ret (b && (false == false)) : raw_code 'bool)) =
      (fun b => ret b).
  { apply functional_extensionality=> b.
    by rewrite eqxx andbT. }
  rewrite bind_ret (sf_bind_zero _ c (fun b => ret (b && (false == true))) h)
    ?addr0 //.
  by move=> b h'; rewrite dPr_ret; case: b; rewrite dunit1E.
Qed.

Lemma shrincs_route_bind_split (T : choice_type) (c : raw_code T)
    (k k0 k1 : T -> raw_code 'bool) h :
  (forall x h', dfst (Pr_code (k x) h') true =
    dfst (Pr_code (k0 x) h') true + dfst (Pr_code (k1 x) h') true) ->
  dfst (Pr_code (x ← c ;; k x) h) true =
    dfst (Pr_code (x ← c ;; k0 x) h) true +
    dfst (Pr_code (x ← c ;; k1 x) h) true.
Proof.
move=> hk.
rewrite !Pr_code_bind !dfst_dlet_commut !dletE.
rewrite -psumD.
- by move=> x; rewrite mulr_ge0 // ge0_mu.
- by move=> x; rewrite mulr_ge0 // ge0_mu.
- exact: summable_mlet.
- exact: summable_mlet.
- apply: eq_psum => -[x h'] /=.
  by rewrite hk mulrDr.
Qed.

Lemma shrincs_route_prefix_link (T : choice_type) L (c : raw_code T)
    hedged q_s q_h route bit :
  ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme false)) c ->
  code_link c (shrincs_post_prf_route_game hedged q_s q_h route bit) =
  code_link c (shrincs_post_prf_game hedged q_s q_h true).
Proof.
move=> hc.
elim: hc => [x|o x k ho hv ih|l k hl hv ih|l v k hl hv ih|op k hv ih] /=.
- reflexivity.
- have hk :
      (fun y => code_link (k y) (shrincs_post_prf_route_game hedged q_s q_h route bit)) =
      (fun y => code_link (k y) (shrincs_post_prf_game hedged q_s q_h true)).
  { exact: functional_extensionality ih. }
  rewrite hk.
  congr (bind _ _).
  change (resolve (shrincs_post_prf_route_game hedged q_s q_h route bit) o x =
    resolve (shrincs_post_prf_game hedged q_s q_h true) o x).
  move: ho; rewrite /path_rom.I_EUCMA_prefix => ho.
  fmap_invert ho.
  + by rewrite shrincs_route_resolve_gen /shrincs_post_prf_game shrincs_prf_resolve_gen.
  + by rewrite shrincs_route_resolve_sign /shrincs_post_prf_game shrincs_prf_resolve_sign.
  + by rewrite shrincs_route_resolve_hash /shrincs_post_prf_game shrincs_prf_resolve_hash.
- congr (getr _ _).
  exact: functional_extensionality ih.
- by rewrite ih.
- congr (sampler _ _).
  exact: functional_extensionality ih.
Qed.

Lemma shrincs_route_forge_split candidate h :
  dfst (Pr_code (shrincs_prf_forge_body true candidate) h) true =
    dfst (Pr_code (shrincs_route_forge_body false true candidate) h) true +
    dfst (Pr_code (shrincs_route_forge_body true true candidate) h) true.
Proof.
rewrite /shrincs_prf_forge_body /shrincs_route_forge_body.
change (fun verdict : bool => (ret (true && verdict) : raw_code 'bool)) with
  (fun verdict : bool => (ret verdict : raw_code 'bool)).
rewrite bind_ret.
exact: shrincs_route_verdict_split.
Qed.

Lemma shrincs_route_measure_split L c hedged q_s q_h h :
  ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme false)) c ->
  dfst (Pr_code (code_link (path_rom.measure (shrincs_rom_scheme false) c)
    (shrincs_post_prf_game hedged q_s q_h true)) h) true =
  dfst (Pr_code (code_link (path_rom.measure (shrincs_rom_scheme false) c)
    (shrincs_post_prf_route_game hedged q_s q_h false true)) h) true +
  dfst (Pr_code (code_link (path_rom.measure (shrincs_rom_scheme false) c)
    (shrincs_post_prf_route_game hedged q_s q_h true true)) h) true.
Proof.
move=> hc.
rewrite /path_rom.measure !code_link_bind !shrincs_route_prefix_link //.
apply: shrincs_route_bind_split => candidate h'.
cbn [code_link].
rewrite !bind_ret !shrincs_route_resolve_forge /shrincs_post_prf_game shrincs_prf_resolve_forge.
exact: shrincs_route_forge_split.
Qed.

(* Nominal rewriting must not normalize the eager secret-key schedules.
   Matching concrete package links otherwise exceeds five minutes. *)
Local Opaque shrincs_post_prf_game shrincs_post_prf_route_game.

Lemma shrincs_post_prf_canonical_split hedged q_s q_h L c vc :
  Pr' (shrincs_forger false L c vc ∘
    shrincs_post_prf_game hedged q_s q_h true)%sep true =
  Pr' (shrincs_forger false L c vc ∘
    shrincs_post_prf_route_game hedged q_s q_h false true)%sep true +
  Pr' (shrincs_forger false L c vc ∘
    shrincs_post_prf_route_game hedged q_s q_h true true)%sep true.
Proof.
pose A := (shrincs_forger false L c vc : nom_package).
pose G := (shrincs_post_prf_game hedged q_s q_h true : nom_package).
pose G0 := (shrincs_post_prf_route_game hedged q_s q_h false true : nom_package).
pose G1 := (shrincs_post_prf_route_game hedged q_s q_h true true : nom_package).
pose pi := fresh (G, (G0, G1)) A.
have hd := @fresh_disjoint _ _ (G, (G0, G1)) A.
fold pi in hd.
rewrite /disj !supp_prod !fdisjointUl in hd.
move/andP: hd => [hd /andP [hd0 hd1]].
change (Pr' (A ∘ G)%sep true = Pr' (A ∘ G0)%sep true + Pr' (A ∘ G1)%sep true).
rewrite -(@rename_alpha _ A pi).
have hda : disj (pi ∙ A) G by rewrite disjC.
have hda0 : disj (pi ∙ A) G0 by rewrite disjC.
have hda1 : disj (pi ∙ A) G1 by rewrite disjC.
have hp (B C : nom_package) (hbc : disj B C) :
    Pr' (B ∘ C)%sep true =
    dfst (Pr_code (code_link (resolve B RUN tt) C) empty_heap) true.
{ by rewrite /Pr' -(link_sep_link hbc) Pr_Pr_code resolve_link. }
etransitivity.
- exact (hp (pi ∙ A) G hda).
- etransitivity.
  2: {
    symmetry.
    exact (f_equal2 (fun x y : Axioms.R => x + y)
      (hp (pi ∙ A) G0 hda0) (hp (pi ∙ A) G1 hda1)).
  }
  have hr : resolve (val (pi ∙ A : nom_package)) RUN tt =
      path_rom.measure (shrincs_rom_scheme false) (pi ∙ c).
  { by rewrite -rename_resolve /A /shrincs_forger ps_forger_run ps_measure_rename. }
  rewrite hr.
  apply: shrincs_route_measure_split.
Qed.

Local Transparent shrincs_post_prf_game shrincs_post_prf_route_game.
