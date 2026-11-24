(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.literal_simulation

    The literal path experiment and the keyed shared-table experiment retain
    the same public key, signing log, budgets and random-oracle table. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params shape games scheme instance
  bridge.model bridge.keygen bridge.sign bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.literal prf.literal_sign prf.literal_relation
  prf.model prf.substitution prf.experiment prf.reduction.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma r_shrincs_prf_literal_forge hedged bit candidate :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄
    path_rom.forge_body (shrincs_rom_scheme hedged) bit candidate ≈
    shrincs_prf_forge_body bit candidate
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_literal_inv (s0,s1) ⦄.
Proof.
rewrite /path_rom.forge_body /path_rom.check_body /shrincs_prf_forge_body
  /shrincs_prf_check_body /getSome.
cbn [bind].
apply: r_shrincs_prf_literal_read => p t hr.
case: p t hr => [[secret pk]|] [st|] hr.
- case: st hr => [tab [kp [pk' [sp next]]]] [ks [he ht hs hv]].
  subst pk'.
  cbn [assertD bind].
  apply: r_shrincs_prf_literal_common.
  rewrite /path_rom.optional_lookup /path_rom.shared_lookup.
  ssprove_valid.
- contradiction.
- contradiction.
- eapply r_bind with (mid := fun _ _ => False).
  + apply r_assertD; first by [].
    by move=> h; discriminate.
  + move=> a0 a1.
    apply r_ret.
    by move=> s0 s1 [].
Qed.

Lemma r_shrincs_prf_literal_hash hedged q_h x :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄
    path_rom.hash_body (shrincs_rom_scheme hedged) q_h x ≈
    path_rom.hash_body (shrincs_rom_scheme false) q_h x
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_literal_inv (s0,s1) ⦄.
Proof.
apply: r_shrincs_prf_literal_common.
rewrite /path_rom.hash_body /path_rom.shared_lookup.
ssprove_valid.
Qed.

Lemma shrincs_prf_public_key_seed pp b d tab pk :
  shrincs_prf_public_key pp b d tab = Some pk -> slice pk 0 16 = pp.
Proof.
rewrite /shrincs_prf_public_key.
case: shrincs_fxmss_node => [sf|]; last discriminate.
set sl := slh.model.xmss.shrincs_slh_xmss_node slh.bridge.table.shrincs_slh_table pp
  (shrincs_prf_stateless_keys pp tab) (4,0,0) slh.params.slh_xmss_height 0.
clearbody sl.
move=> [<-].
have [hp _ _] := shrincs_fxmss_rom_public_key_slices pp sl sf.
exact hp.
Qed.

Lemma r_shrincs_prf_literal_get {T : choiceType} (l : Location)
    (f g : l -> raw_code T) (post : postcond T T) :
  l.1 \notin domm shrincs_prf_literal_private ->
  (forall v, ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄ f v ≈ g v ⦃ post ⦄) ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄
    (v ← get l ;; f v) ≈ (v ← get l ;; g v) ⦃ post ⦄.
Proof.
move=> hl h.
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get l)); last exact h.
apply cmd_get_preserve_pre.
move=> s0 s1 [hi hr].
exact: hi l hl.
Qed.

Lemma r_shrincs_prf_literal_put {T : choiceType} (l : Location) (v : l)
    (c0 c1 : raw_code T) (post : postcond T T) :
  l.1 \notin [:: shrincs_prf_literal_st_loc.1; shrincs_prf_st_loc.1] ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄ c0 ≈ c1 ⦃ post ⦄ ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄
    (#put l := v ;; c0) ≈ (#put l := v ;; c1) ⦃ post ⦄.
Proof.
move=> hl h.
eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _) (cmd_put l v)).
- apply cmd_put_preserve_pre.
  exact: shrincs_prf_literal_put hl.
- by move=> [].
Qed.

Lemma r_shrincs_prf_literal_gen hedged sp :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄
    path_rom.gen_body (shrincs_rom_scheme hedged) sp ≈
    shrincs_prf_gen_body shrincs_prf_keyed_keys (dBytes 16) sp
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_literal_inv (s0,s1) ⦄.
Proof.
rewrite /path_rom.gen_body /shrincs_prf_gen_body.
eapply r_assertD; first by [].
move=> hv _.
apply: r_shrincs_prf_literal_read => p t hr.
case: p t hr => [p|] [t|] hr.
- apply r_assertD; first by [].
  by move=> h; discriminate.
- by case: p hr => [secret pk].
- by case: t hr => [tab [kp [pk [setup next]]]].
- apply r_assertD; first by [].
  move=> _ _.
  apply: r_shrincs_prf_literal_get; first by fmap_solve.
  move=> done.
  apply r_assertD; first by [].
  move=> hd _.
  change (path_rom.ps_keygen (shrincs_rom_scheme hedged) sp) with (shrincs_rom_keygen sp).
  rewrite /shrincs_rom_keygen /shrincs_prf_keyed_keys.
  cbn [bind].
  set d16 := dBytes 16.
  clearbody d16.
  cbn [prog].
  rewrite ?bind_assoc.
  setoid_rewrite bind_assoc.
  eapply r_transR.
  + eapply (r_swap_scheme_scheme d16 d16); exact: prog_valid.
  + eapply (r_scheme_bind d16); first exact: prog_valid.
    move=> ks.
    cbv beta.
    eapply r_transL.
    * rewrite ?bind_assoc.
      setoid_rewrite bind_assoc.
      eapply (r_swap_scheme_scheme d16 d16); exact: prog_valid.
    * eapply (r_scheme_bind d16); first exact: prog_valid.
      move=> pp.
      cbv beta.
      cbn [bind].
      eapply (r_scheme_bind d16); first exact: prog_valid.
      move=> kp.
      cbv beta.
      rewrite (shrincs_prf_literal_keygen pp ks kp sp hv).
      set tab := shrincs_prf_real_table pp sp.1 sp.2 ks.
      have ht : tab = shrincs_prf_real_table pp sp.1 sp.2 ks := erefl.
      clearbody tab.
      case hp: (shrincs_prf_public_key pp sp.1 sp.2 tab) => [pk|].
      -- cbn [bind].
         apply r_put_lhs.
         apply r_put_rhs.
         apply r_ret.
         move=> s0 s1 [v [[w [hi ->]] ->]].
         split; first reflexivity.
         apply: shrincs_prf_literal_set hi.1 _.
         have hpp := shrincs_prf_public_key_seed pp sp.1 sp.2 tab pk hp.
         exists ks.
         rewrite /shrincs_prf_literal_state_rel hpp shrincs_fxmss_rom_counter_zero.
         by split.
      -- eapply r_transL; first apply r_fail_bind_rhs.
         apply r_fail.
Qed.
