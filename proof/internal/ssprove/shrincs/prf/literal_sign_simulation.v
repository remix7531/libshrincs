(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.literal_sign_simulation

    Signing preserves the shared table and the literal byte state, including
    refused requests, exhausted stateful paths and hedged stateless signing. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params shape games scheme instance
  bridge.model bridge.keygen bridge.sign bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.literal prf.literal_sign prf.literal_relation prf.literal_sign_state
  prf.model prf.substitution prf.experiment prf.reduction.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma r_shrincs_prf_literal_sign_stateless (hedged : bool)
    (cm : shrincs_message) (secret : shrincs_secret)
    (pk : bytes 48) (tab : shrincs_prf_key_table) (kp : bytes 16)
    (sp : shrincs_setup) (next : nat) :
  shrincs_prf_literal_state_rel (Some (secret,pk))
    (Some (tab,(kp,(pk,(sp,next))))) ->
  fxmss_sf_message_valid cm ->
  ⊢ ⦃ fun '(s0,s1) =>
      shrincs_prf_literal_at (Some (tab,(kp,(pk,(sp,next))))) (s0,s1) ⦄
    (x ← path_rom.ps_sign_prepare (shrincs_rom_scheme hedged)
      (secret,pk).1 cm true ;;
    let: (sk', (query, aux)) := x in
    #put path_rom.ps_st_loc (shrincs_rom_scheme hedged) := Some (sk',(secret,pk).2) ;;
    md ← path_rom.optional_lookup (shrincs_rom_scheme hedged) query ;;
    ret (path_rom.ps_sign_finish (shrincs_rom_scheme hedged) aux md)) ≈
    (random ← message.shrincs_prf_msg_randomness hedged (slice pk 0 16) ;;
      r ← shrincs_prf_keyed_randomizer kp
        (inputs.shrincs_slh_prf_msg_input random
          (shrincs_sf_bound_message cm.2 cm.1 (slice pk 32 16))) ;;
      ret (Some (shrincs_prf_stateless_signature (slice pk 0 16)
        (slice pk 16 16) (slice pk 32 16) tab r cm)))
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_literal_inv (s0,s1) ⦄.
Proof.
move=> hrel hm.
have [ks [hpk_eq ht hs hv]] := hrel.
rewrite shrincs_prf_literal_stateless_code /message.shrincs_prf_msg_randomness.
case eh: hedged.
- eapply (r_scheme_bind (dBytes 16)); first exact: prog_valid.
  move=> random.
  rewrite /shrincs_prf_keyed_randomizer.
  cbn [bind].
  apply: r_shrincs_prf_literal_reply; first exact hrel.
  exact: (shrincs_prf_literal_stateless_finish
    (shrincs_prf_literal_tree (slice pk 0 16) (slice pk 16 16) (slice pk 32 16) sp)
    ks kp next cm (Some random) secret tab hs ht hm).
- rewrite /shrincs_prf_keyed_randomizer.
  cbn [bind].
  apply: r_shrincs_prf_literal_reply; first exact hrel.
  exact: (shrincs_prf_literal_stateless_finish
    (shrincs_prf_literal_tree (slice pk 0 16) (slice pk 16 16) (slice pk 32 16) sp)
    ks kp next cm None secret tab hs ht hm).
Qed.

Lemma r_shrincs_prf_literal_sign_stateful (hedged : bool)
    (cm : shrincs_message) (secret : shrincs_secret)
    (pk : bytes 48) (tab : shrincs_prf_key_table) (kp : bytes 16)
    (sp : shrincs_setup) (next : nat) :
  shrincs_prf_literal_state_rel (Some (secret,pk))
    (Some (tab,(kp,(pk,(sp,next))))) ->
  fxmss_sf_message_valid cm ->
  ⊢ ⦃ fun '(s0,s1) =>
      shrincs_prf_literal_at (Some (tab,(kp,(pk,(sp,next))))) (s0,s1) ⦄
    (x ← path_rom.ps_sign_prepare (shrincs_rom_scheme hedged)
      (secret,pk).1 cm false ;;
    let: (sk', (query, aux)) := x in
    #put path_rom.ps_st_loc (shrincs_rom_scheme hedged) := Some (sk',(secret,pk).2) ;;
    md ← path_rom.optional_lookup (shrincs_rom_scheme hedged) query ;;
    ret (path_rom.ps_sign_finish (shrincs_rom_scheme hedged) aux md)) ≈
    (match shrincs_fxmss_select_leaf sp.1 sp.2 next with
    | Some a =>
      #put shrincs_prf_st_loc := Some (tab,(kp,(pk,(sp,next.+1)))) ;;
      r ← shrincs_prf_keyed_randomizer kp
        (inputs.shrincs_fxmss_prf_msg_input (slice pk 0 16) a
          (shrincs_sf_bound_message cm.2 cm.1 (slice pk 16 16))) ;;
      md ← path_rom.shared_lookup (shrincs_rom_scheme false)
        (r, ((slice pk 0 16,slice pk 32 16),
          ((Z.to_nat (wunsigned a.1),Z.to_nat (wunsigned a.2)),
            shrincs_sf_bound_message cm.2 cm.1 (slice pk 16 16)))) ;;
      ret (shrincs_prf_stateful_signature (slice pk 0 16) sp.1 sp.2 tab a r md)
    | None => ret None
    end)
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_literal_inv (s0,s1) ⦄.
Proof.
move=> hrel hm.
have [ks [hpk_eq ht hs hv]] := hrel.
change (path_rom.ps_sign_prepare (shrincs_rom_scheme hedged) (secret,pk).1 cm false)
  with (shrincs_sign_prepare hedged secret cm false).
rewrite /shrincs_sign_prepare.
cbn [prog bind].
cbn beta iota zeta.
set tree := shrincs_prf_literal_tree (slice pk 0 16) (slice pk 16 16)
  (slice pk 32 16) sp in hs.
have hl : shrincs_fxmss_structure_legal tree.2.1 tree.2.2 := hv.
have hquery := shrincs_prf_literal_stateful_query tree ks kp next cm hl hm.
have hnext := shrincs_fxmss_rom_sign_next_schedule tree ks kp next cm hl.
rewrite hs hquery hnext.
change tree.2 with sp.
change tree.1.1.1 with (slice pk 0 16).
change tree.1.1.2 with (slice pk 16 16).
change tree.1.2 with (slice pk 32 16).
case ha: (shrincs_fxmss_select_leaf sp.1 sp.2 next) => [a|].
- have [_ hq] := shrincs_fxmss_select_leaf_some _ _ _ _ ha.
  rewrite hq.
  apply r_put_lhs.
  apply r_put_rhs.
  eapply rpre_weaken_rule with
    (pre := fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1)); last first.
  { move=> s0 s1 [v [[w [hi ->]] ->]].
    apply: shrincs_prf_literal_set hi.1.1 _.
    exists ks. by split. }
  rewrite /path_rom.optional_lookup /shrincs_prf_keyed_randomizer.
  cbn [bind].
  rewrite bind_assoc.
  cbn [bind].
  eapply r_bind with (mid := fun '(x0,s0) '(x1,s1) =>
    x0=x1 /\ shrincs_prf_literal_inv (s0,s1)).
  + apply: r_shrincs_prf_literal_common.
     rewrite /path_rom.shared_lookup.
     ssprove_valid.
  + move=> md0 md1.
     apply r_ret => s0 s1 [he hi].
     subst md1.
     split; last exact hi.
     cbn [path_rom.ps_sign_finish shrincs_rom_scheme shrincs_sign_finish].
     rewrite ht.
     exact: (shrincs_prf_literal_stateful_finish tree ks kp next cm a md0 hl hm ha).
- have hq := shrincs_prf_select_leaf_none sp.1 sp.2 next hv ha.
  rewrite hq /path_rom.optional_lookup.
  cbn [bind].
  cbn [path_rom.ps_sign_finish shrincs_rom_scheme shrincs_sign_finish].
  apply: r_shrincs_prf_literal_exhausted.
  exists ks.
  split; [reflexivity | exact ht | reflexivity | exact hv].
Qed.

Lemma r_shrincs_prf_literal_sign (hedged : bool) (q_s : nat)
    (request : shrincs_message × 'bool) :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄
    path_rom.sign_body (shrincs_rom_scheme hedged) q_s request ≈
    shrincs_prf_sign_body shrincs_prf_keyed_randomizer hedged q_s request
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_literal_inv (s0,s1) ⦄.
Proof.
rewrite /path_rom.sign_body /shrincs_prf_sign_body /getSome.
cbn [bind].
apply: r_shrincs_prf_literal_read_at => p t hr.
case: p t hr => [[secret pk]|] [st|] hr; last first.
- apply r_assertD; first by [].
  by move=> h; discriminate.
- by case: st hr => [tab [kp [pk' [sp next]]]].
- contradiction.
- have hrel := hr.
  case: st hr hrel => [tab [kp [pk' [sp next]]]] [ks [he ht hs hv]] hrel.
  subst pk'.
  apply r_assertD; first by [].
  move=> _ _.
  cbn beta iota zeta.
  apply: r_shrincs_prf_literal_at_get; first by fmap_solve.
  move=> done.
  apply r_assertD; first by [].
  move=> hd _.
  apply: r_shrincs_prf_literal_at_get; first by fmap_solve.
  move=> count.
  apply r_assertD; first by [].
  move=> hc _.
  apply: r_shrincs_prf_literal_at_put; first by [].
  apply: r_shrincs_prf_literal_at_get; first by fmap_solve.
  move=> log.
  apply: r_shrincs_prf_literal_at_put; first by [].
  change (path_rom.ps_message_valid (shrincs_rom_scheme hedged) request.1)
    with (fxmss_sf_message_valid request.1).
  case hm: (fxmss_sf_message_valid request.1); last first.
  { apply r_ret. by move=> s0 s1 [hi _]; split. }
  cbn beta iota zeta.
  case hp: request.2.
  + exact: (r_shrincs_prf_literal_sign_stateless
      hedged request.1 secret pk tab kp sp next hrel hm).
  + exact: (r_shrincs_prf_literal_sign_stateful
      hedged request.1 secret pk tab kp sp next hrel hm).
Qed.
