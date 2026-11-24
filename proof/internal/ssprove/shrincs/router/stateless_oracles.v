(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateless_oracles

    Oracle simulations for the stateless router and its ideal-key SLH
    endpoint, preserving the shared ROM and all-attempt signing log. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules chain.ud games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import games instance scheme model.wire
  prf.inputs prf.schedule bridge.model bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.model
  prf.inputs prf.substitution prf.sampling prf.schedule router.split router.stateless router.stateless_sim.
From Shrincs.internal.ssprove.slh Require Import games params model.address
  bridge.table.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt Lia.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_stateless_inv_put_public q_s slack (l : Location) (v : l) :
  l.1 \in [:: path_rom.ps_hcnt_loc.1; shrincs_prf_rom_loc.1] ->
  put_pre_cond l v (shrincs_stateless_inv q_s slack).
Proof.
move=> hl.
rewrite /shrincs_stateless_inv.
apply: put_pre_cond_conj.
- apply: shrincs_stateless_core_inv_put.
  move: hl; rewrite !in_cons in_nil orbF.
  case/orP=> /eqP ->; reflexivity.
- apply: put_pre_cond_rel_app.
  move: hl; rewrite !in_cons in_nil orbF.
  case/orP=> /eqP ->; reflexivity.
Qed.

Lemma r_shrincs_stateless_hash q_s q_h x :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) ⦄
    path_rom.hash_body (shrincs_rom_scheme false) q_h x ≈
    path_rom.hash_body (shrincs_rom_scheme false) q_h x
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.
Proof.
rewrite /path_rom.hash_body.
ssprove_sync.
{ move=> s0 s1 [[[[[hi hs] hr] hl] hc] hd].
  exact: hi path_rom.ps_done_loc (ltac:(fmap_solve)). }
move=> done.
apply: (r_reflexivity_alt (L := [fmap path_rom.ps_hcnt_loc; shrincs_prf_rom_loc])
  (shrincs_stateless_inv q_s 0)).
- rewrite /path_rom.shared_lookup.
  ssprove_valid.
- move=> l hl s0 s1 [[[[[hi hs] hr] hlog] hc] hd].
  apply: hi.
  by fmap_invert hl; fmap_solve.
- move=> l v hl.
  apply: shrincs_stateless_inv_put_public.
  by fmap_invert hl.
Qed.

Lemma shrincs_stateless_state_initialized full local component :
  shrincs_stateless_state_rel full local component ->
  isSome full = isSome local /\ isSome full = isSome component.
Proof.
case: full => [full|]; case: local => [local|]; case: component => [component|].
all: rewrite /shrincs_stateless_state_rel; try by [].
Qed.

Lemma r_shrincs_stateless_gen hedged q_s sp :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) ⦄
    shrincs_prf_gen_body shrincs_prf_uniform_keys (ret (zeros 16)) sp ≈
    code_link (shrincs_stateless_gen_body sp) (slh_ideal_eucma_game hedged q_s true)
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.
Proof.
rewrite /shrincs_prf_gen_body /shrincs_stateless_gen_body code_link_assertD.
apply: r_assertD_same => hvalid.
eapply r_get_remember_lhs => st0.
eapply r_get_remember_rhs => st1.
eapply (r_fact (isSome st0 = isSome st1)).
{
move=> s0 s1 [[[[[[[hi hs] hr] hl] hc] hd] h0] h1].
have he := proj1 (shrincs_stateless_state_initialized _ _ _ hs).
rewrite /rem_inv /get_side /= in h0 h1.
rewrite -h0 -h1.
exact he.
}
move=> hst.
fold @code_link.
rewrite code_link_assertD.
eapply r_assertD; first by rewrite hst.
move=> h0 h1.
case: st0 hst h0 => [st0|]; first discriminate.
case: st1 h1 => [st1|]; first discriminate.
move=> _ _ _.
eapply r_get_vs_get_remember_lhs.
-
move=> done.
fold @code_link.
rewrite code_link_assertD.
apply: r_assertD_same => hdone.
cbn [code_link].
fold @code_link.
have hresolve : resolve (slh_ideal_eucma_game hedged q_s true)
    (mkopsig slh_GEN 'unit slh_public_key) tt = slh_gen_body.
{
by rewrite /slh_ideal_eucma_game /resolve /= coerce_kleisliE.
}
rewrite hresolve /slh_gen_body.
eapply (r_get_bind_rhs slh_state_loc None).
+
move=> s0 s1 [[[[[[[[hi hs] hr] hl] hc] hd] h0] h1] hdone0].
cbv beta iota delta [rel_app get_side fst snd] in hs.
rewrite /rem_inv /get_side /= in h0.
rewrite h0 /shrincs_stateless_state_rel in hs.
case hst: (get_heap s1 slh_state_loc) => [st|]; last reflexivity.
rewrite hst in hs.
by case: (get_heap s1 shrincs_prf_st_loc) hs.
+
cbn [isSome].
eapply r_bind_assertD_rhs; first by [].
move=> _.
eapply (r_get_bind_rhs slh_done_loc done).
*
move=> s0 s1 [[[[[[[[hi hs] hr] hl] hc] hd] h0] h1] hdone0].
rewrite /rem_inv /get_side /= in hdone0.
cbv beta iota delta [rel_app get_side fst snd] in hd.
exact: eq_trans (esym hd) hdone0.
*
eapply r_bind_assertD_rhs; first by [].
move=> _.
rewrite bind_assoc.
eapply r_scheme_bind; first exact: prog_valid.
move=> pp.
rewrite bind_assoc -(shrincs_stateless_sample_schedule pp) bind_assoc.
case: sp hvalid => b d hvalid.
eapply rpre_weaken_rule with (pre := fun '(s0,s1) =>
  shrincs_stateless_inv q_s 0 (s0,s1) /\ get_heap s0 shrincs_prf_st_loc = None).
2: by move=> s0 s1 [[[hi h0] h1] hd]; split.
have transfer (x0 x1 y0 y1 : raw_code (bytes 48)) :
  x0 = y0 -> x1 = y1 ->
  (⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) /\
      get_heap s0 shrincs_prf_st_loc = None ⦄ y0 ≈ y1
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄) ->
  (⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) /\
      get_heap s0 shrincs_prf_st_loc = None ⦄ x0 ≈ x1
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄).
{
by move=> -> ->.
}
eapply transfer.
3: exact (@r_shrincs_stateless_gen_samples q_s pp b d).
+
congr (bind _ _).
+
congr (bind _ _).
apply boolp.funext => sl.
cbn [bind fst snd].
congr (putr _ _ _).
apply: (code_link_scheme shrincs_prf_locations).
rewrite /shrincs_prf_sample_table.
ssprove_valid.
exact: sample_seq_valid.
Qed.

Lemma shrincs_stateless_forwarded_fresh (sf_root : bytes 16)
    (cm : shrincs_message) (full : seq shrincs_message) (forwarded : seq slh_message) :
  {subset forwarded <= [seq shrincs_fxmss_rom_embed_message sf_root m | m <- full]} ->
  cm \notin full ->
  shrincs_fxmss_rom_embed_message sf_root cm \notin forwarded.
Proof.
move=> hsub hfresh.
apply/negP=> hmem.
have /mapP [cm' hcm' he] := hsub _ hmem.
have hc := @shrincs_fxmss_rom_embed_message_inj sf_root cm cm' he.
subst cm'.
exact: (negP hfresh hcm').
Qed.

Lemma shrincs_stateless_empty_verify message ctx pp root :
  slh_dsa_verify message [::] ctx pp root = false.
Proof.
rewrite /slh_dsa_verify.
case: (size ctx <= 255); reflexivity.
Qed.

Lemma shrincs_stateless_terminal_verdict (pk : bytes 48) (cm : shrincs_message)
    (signature : shrincs_signature) (log : seq shrincs_message)
    (forwarded : seq slh_message) (md : option (bytes 32)) :
  {subset forwarded <= [seq shrincs_fxmss_rom_embed_message (slice pk 32 16) m
    | m <- log]} ->
  (shrincs_stateless_route signature -> md = None) ->
  let verdict := fxmss_sf_message_valid cm &&
    shrincs_verify_finish pk cm signature md && (cm \notin log) in
  slh_message_valid (shrincs_fxmss_rom_embed_message (slice pk 32 16) cm) &&
    (shrincs_fxmss_rom_embed_message (slice pk 32 16) cm \notin forwarded) &&
    slh_dsa_verify (shrincs_fxmss_rom_embed_message (slice pk 32 16) cm).2
      (if verdict && shrincs_stateless_route signature then behead signature else [::])
      (shrincs_fxmss_rom_embed_message (slice pk 32 16) cm).1
      (slice pk 0 16) (slice pk 16 16) =
  verdict && shrincs_stateless_route signature.
Proof.
move=> hlog hmd verdict.
case hv: (verdict && shrincs_stateless_route signature).
- move/andP: hv => [hv hr].
  rewrite /verdict in hv.
  move/andP: hv => [/andP [hm hs] hf].
  rewrite (hmd hr) in hs.
  rewrite (@shrincs_stateless_verify pk cm signature hr) hm in hs.
  rewrite (@shrincs_stateless_message_valid (slice pk 32 16) cm hm).
  rewrite (@shrincs_stateless_forwarded_fresh (slice pk 32 16) cm log forwarded hlog hf).
  by rewrite hs.
- by rewrite shrincs_stateless_empty_verify andbF.
Qed.
