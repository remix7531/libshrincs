(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.literal_sign_state

    Signing preserves the shared table and the literal byte state, including
    refused requests, exhausted stateful paths and hedged stateless signing. *)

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

Definition shrincs_prf_literal_at (t : option shrincs_prf_state) : precond :=
  shrincs_prf_literal_inv ⋊ rel_app [:: (rhs,shrincs_prf_st_loc)] (fun x => x = t).

Lemma shrincs_prf_literal_at_put t (l : Location) (v : l) :
  l.1 \notin [:: shrincs_prf_literal_st_loc.1; shrincs_prf_st_loc.1] ->
  put_pre_cond l v (shrincs_prf_literal_at t).
Proof.
move=> hl.
apply: put_pre_cond_conj; first exact: shrincs_prf_literal_put hl.
apply: put_pre_cond_rel_app.
by move: hl; rewrite /= !in_cons !orbF => /norP [_ h].
Qed.

Lemma r_shrincs_prf_literal_read_at {T : choiceType}
    (f : option (shrincs_secret × bytes 48) -> raw_code T)
    (g : option shrincs_prf_state -> raw_code T) (post : postcond T T) :
  (forall p t, shrincs_prf_literal_state_rel p t ->
    ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_at t (s0,s1) ⦄ f p ≈ g t ⦃ post ⦄) ->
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
by move=> s0 s1 [[hi hp] ht]; split.
Qed.

Lemma r_shrincs_prf_literal_at_get {T : choiceType} t (l : Location)
    (f g : l -> raw_code T) (post : postcond T T) :
  l.1 \notin domm shrincs_prf_literal_private ->
  (forall v, ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_at t (s0,s1) ⦄ f v ≈ g v ⦃ post ⦄) ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_at t (s0,s1) ⦄
    (v ← get l ;; f v) ≈ (v ← get l ;; g v) ⦃ post ⦄.
Proof.
move=> hl h.
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get l)); last exact h.
apply cmd_get_preserve_pre.
move=> s0 s1 [[hi hr] ht].
exact: hi l hl.
Qed.

Lemma r_shrincs_prf_literal_at_put {T : choiceType} t (l : Location) (v : l)
    (c0 c1 : raw_code T) (post : postcond T T) :
  l.1 \notin [:: shrincs_prf_literal_st_loc.1; shrincs_prf_st_loc.1] ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_at t (s0,s1) ⦄ c0 ≈ c1 ⦃ post ⦄ ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_at t (s0,s1) ⦄
    (#put l := v ;; c0) ≈ (#put l := v ;; c1) ⦃ post ⦄.
Proof.
move=> hl h.
eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _) (cmd_put l v)).
- apply cmd_put_preserve_pre.
  exact: shrincs_prf_literal_at_put hl.
- by move=> [].
Qed.

Local Opaque get_heap set_heap.

Lemma shrincs_prf_literal_at_set_left p t s0 s1 :
  shrincs_prf_literal_at t (s0,s1) -> shrincs_prf_literal_state_rel p t ->
  shrincs_prf_literal_at t (set_heap s0 shrincs_prf_literal_st_loc p,s1).
Proof.
move=> [[hi hr] ht] hp.
split; last exact ht.
split.
- apply: heap_ignore_set_l hi.
  by rewrite /shrincs_prf_literal_private !domm_set !in_fset1U /=.
- cbv beta iota delta [rel_app get_side fst snd] in ht |- *.
  rewrite -> (get_set_heap_eq s0 shrincs_prf_literal_st_loc p).
  by rewrite ht.
Qed.


Lemma shrincs_prf_select_leaf_none b d q :
  shrincs_fxmss_structure_legal b d ->
  shrincs_fxmss_select_leaf b d q = None ->
  (q < shrincs_fxmss_leaf_count b d) = false.
Proof.
move=> hl.
rewrite /shrincs_fxmss_select_leaf hl andTb.
case hq: (q < shrincs_fxmss_leaf_count b d); last by [].
clear hl hq.
case: b; first discriminate.
case: (q == d); discriminate.
Qed.

Lemma r_shrincs_prf_literal_exhausted hedged p t :
  shrincs_prf_literal_state_rel p t ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_at t (s0,s1) ⦄
    (#put path_rom.ps_st_loc (shrincs_rom_scheme hedged) := p ;;
      ret (@None shrincs_signature)) ≈ ret None
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_literal_inv (s0,s1) ⦄.
Proof.
move=> hr.
apply r_put_lhs.
apply r_ret.
move=> s0 s1 [u [hi ->]].
split; first reflexivity.
exact: (shrincs_prf_literal_at_set_left p t u s1 hi hr).1.
Qed.

Lemma r_shrincs_prf_literal_reply {T : choiceType} hedged p t (x y : T) :
  shrincs_prf_literal_state_rel p t -> x = y ->
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_at t (s0,s1) ⦄
    (#put path_rom.ps_st_loc (shrincs_rom_scheme hedged) := p ;; ret x) ≈ ret y
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_literal_inv (s0,s1) ⦄.
Proof.
move=> hr ->.
apply r_put_lhs.
apply r_ret.
move=> s0 s1 [u [hi ->]].
split; first reflexivity.
exact: (shrincs_prf_literal_at_set_left p t u s1 hi hr).1.
Qed.

(* Sealing preparation as a code equation avoids expensive conversion of
   its sampler inside the relational signing continuation. *)
Lemma shrincs_prf_literal_stateless_code hedged
    (secret : shrincs_secret) (pk : bytes 48) (cm : shrincs_message) :
  (x ← path_rom.ps_sign_prepare (shrincs_rom_scheme hedged) (secret,pk).1 cm true ;;
    let: (sk', (query, aux)) := x in
    #put path_rom.ps_st_loc (shrincs_rom_scheme hedged) := Some (sk',(secret,pk).2) ;;
    md ← path_rom.optional_lookup (shrincs_rom_scheme hedged) query ;;
    ret (path_rom.ps_sign_finish (shrincs_rom_scheme hedged) aux md)) =
  (if hedged then
    random ← dBytes 16 ;;
    #put path_rom.ps_st_loc (shrincs_rom_scheme hedged) := Some (secret,pk) ;;
    ret (shrincs_sign_path cm.2 cm.1 secret.1 secret.2 true (Some random))
  else
    #put path_rom.ps_st_loc (shrincs_rom_scheme hedged) := Some (secret,pk) ;;
    ret (shrincs_sign_path cm.2 cm.1 secret.1 secret.2 true None)).
Proof.
change (path_rom.ps_sign_prepare (shrincs_rom_scheme hedged) (secret,pk).1 cm true)
  with (shrincs_sign_prepare hedged secret cm true).
rewrite /shrincs_sign_prepare /path_rom.optional_lookup.
set d16 := dBytes 16.
clearbody d16.
cbn [prog].
case: hedged.
- rewrite ?bind_assoc.
  reflexivity.
- reflexivity.
Qed.
