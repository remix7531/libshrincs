(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.literal_relation

    The heap relation identifies literal secret bytes with their shared PRF
    table, retaining the same public key, budgets, log and random oracle. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params shape games scheme instance
  bridge.model bridge.keygen bridge.sign bridge.oracles.
From Shrincs.internal.ssprove.shrincs Require Import prf.literal prf.literal_sign
  prf.model prf.substitution prf.experiment prf.reduction.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_prf_literal_st_loc := path_rom.ps_st_loc (shrincs_rom_scheme false).
Definition shrincs_prf_literal_private : Locations :=
  [fmap shrincs_prf_literal_st_loc; shrincs_prf_st_loc].

Definition shrincs_prf_literal_state_rel
    (p : option (shrincs_secret × bytes 48)) (t : option shrincs_prf_state) : Prop :=
  match p, t with
  | None, None => True
  | Some (secret,pk), Some (tab,(kp,(pk',(sp,next)))) =>
      exists ks, [/\ pk = pk',
        tab = shrincs_prf_real_table (slice pk 0 16) sp.1 sp.2 ks,
        secret = (shrincs_fxmss_rom_pack_secret
          (shrincs_prf_literal_tree (slice pk 0 16) (slice pk 16 16)
            (slice pk 32 16) sp) ks kp, shrincs_fxmss_rom_counter sp next) &
        shrincs_setup_valid sp]
  | _, _ => False
  end.

Definition shrincs_prf_literal_inv : precond :=
  heap_ignore shrincs_prf_literal_private ⋊ rel_app
    [:: (lhs,shrincs_prf_literal_st_loc); (rhs,shrincs_prf_st_loc)]
    shrincs_prf_literal_state_rel.

Lemma shrincs_prf_literal_invariant hedged q_s q_h bit :
  Invariant (loc (shrincs_eucma_game hedged q_s q_h bit))
    (loc (shrincs_keyed_game hedged q_s q_h bit)) shrincs_prf_literal_inv.
Proof.
change (Invariant (path_rom.ps_locations (shrincs_rom_scheme false))
  shrincs_prf_locations shrincs_prf_literal_inv).
rewrite /shrincs_prf_literal_inv.
ssprove_invariant.
by rewrite /shrincs_prf_literal_state_rel /rel_empty /=.
Qed.

Lemma shrincs_prf_literal_put (l : Location) (v : l) :
  l.1 \notin [:: shrincs_prf_literal_st_loc.1; shrincs_prf_st_loc.1] ->
  put_pre_cond l v shrincs_prf_literal_inv.
Proof.
move=> hl.
rewrite /shrincs_prf_literal_inv.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
apply: put_pre_cond_rel_app.
by move: hl; rewrite /= !in_cons !orbF.
Qed.

(* Keep dependent heap projections intact when rewriting their laws. *)
Local Opaque get_heap set_heap.

Lemma shrincs_prf_literal_set p t s0 s1 :
  heap_ignore shrincs_prf_literal_private (s0,s1) ->
  shrincs_prf_literal_state_rel p t ->
  shrincs_prf_literal_inv
    (set_heap s0 shrincs_prf_literal_st_loc p, set_heap s1 shrincs_prf_st_loc t).
Proof.
move=> hi hr; split.
- apply: heap_ignore_set_l;
    first by rewrite /shrincs_prf_literal_private !domm_set !in_fset1U /=.
  apply: heap_ignore_set_r hi.
  by rewrite /shrincs_prf_literal_private !domm_set !in_fset1U /=.
- cbv beta iota delta [rel_app get_side fst snd].
  rewrite -> (get_set_heap_eq s0 shrincs_prf_literal_st_loc p).
  rewrite -> (get_set_heap_eq s1 shrincs_prf_st_loc t).
  exact hr.
Qed.

Lemma shrincs_prf_literal_read s0 s1 p t :
  shrincs_prf_literal_inv (s0,s1) ->
  get_heap s0 shrincs_prf_literal_st_loc = p -> get_heap s1 shrincs_prf_st_loc = t ->
  shrincs_prf_literal_state_rel p t.
Proof.
move=> [hi hr] hp ht.
cbv beta iota delta [rel_app get_side fst snd] in hr.
by rewrite hp ht in hr.
Qed.

Lemma r_shrincs_prf_literal_read {T : choiceType}
    (f : option (shrincs_secret × bytes 48) -> raw_code T)
    (g : option shrincs_prf_state -> raw_code T) (post : postcond T T) :
  (forall p t, shrincs_prf_literal_state_rel p t ->
    ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄ f p ≈ g t ⦃ post ⦄) ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄
    (p ← get shrincs_prf_literal_st_loc ;; f p) ≈
    (t ← get shrincs_prf_st_loc ;; g t) ⦃ post ⦄.
Proof.
move=> h.
eapply r_get_remember_lhs => p.
eapply r_get_remember_rhs => t.
eapply (r_fact (shrincs_prf_literal_state_rel p t)).
{ move=> s0 s1 [[hi hp] ht]. exact: shrincs_prf_literal_read hi hp ht. }
move=> hr.
eapply rpre_weaken_rule; first exact: h p t hr.
by move=> s0 s1 [[hi _] _].
Qed.

Definition shrincs_prf_literal_common_locations : Locations :=
  [fmap path_rom.ps_done_loc; path_rom.ps_scnt_loc; path_rom.ps_hcnt_loc;
    shrincs_prf_log_loc; shrincs_prf_rom_loc].

Lemma r_shrincs_prf_literal_common {T : choiceType} (c : raw_code T) :
  ValidCode shrincs_prf_literal_common_locations [interface] c ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄ c ≈ c
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_literal_inv (s0,s1) ⦄.
Proof.
move=> vc.
apply: (r_reflexivity_alt shrincs_prf_literal_inv _ vc).
- move=> l hl s0 s1 [hi hr]. apply: hi. by fmap_invert hl; fmap_solve.
- move=> l v hl. apply: shrincs_prf_literal_put. by fmap_invert hl.
Qed.

