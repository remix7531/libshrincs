(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_inv

    The leaves that the ITSR log names, as OpenPRE slots, and the invariant of
    the randomizer table: every cached randomizer was logged with its message.
    The revealed slots of a signature are the slots of its ITSR entry. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table bridge.model bridge.fors bridge.digest games fors.coverage
  fors.leaf_hop fors.sim_keys fors.sim_sign fors.sim_data fors.cover fors.sim.
From Shrincs.internal.ssprove.lib Require Import games.open_pre.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.

Local Opaque slh_wots_sched slh_fors_sched.

(** The flat slots of the leaves of one ITSR entry. *)
Definition slh_itsr_slots (R : bytes 16) (m : kh_M shrincs_itsr_khf) :
    seq nat :=
  [seq c.1 * slh_fors_span + c.2 | c <- slh_itsr_opened R m].

Definition slh_ilog_slots
    (ilog : seq (kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf)) : seq nat :=
  flatten [seq slh_itsr_slots e.1 e.2 | e <- ilog].

Lemma map_enum_iota (T : Type) (f : 'I_slh_fors_count -> T) (g : nat -> T) :
  (forall j : 'I_slh_fors_count, f j = g j) ->
  [seq f j | j <- enum 'I_slh_fors_count] = [seq g j | j <- iota 0 slh_fors_count].
Proof.
move=> h.
rewrite -(val_enum_ord slh_fors_count) -map_comp.
by apply: eq_map => j; rewrite /comp h.
Qed.

Lemma slh_sign_slots_itsr R pk cm :
  slh_sign_slots R pk cm = slh_itsr_slots R (slh_itsr_message pk cm).
Proof.
rewrite /slh_sign_slots /slh_itsr_slots /slh_itsr_opened /slh_itsr_message
  /slh_sign_inst /slh_sign_coord /slh_sign_indices.
case: (slh_dsa_digest_message R pk.1 pk.2 (slh_frame cm)) => [[md tree] leaf].
rewrite -map_comp.
apply: map_enum_iota => j.
rewrite /comp /= shrincs_slh_sha256_fors_index_eq /shrincs_slh_spec_fors_index.
reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The invariant between the cover game and the simulation *)

Definition sim_private : Locations :=
  unionm slh_cover_locations
    (unionm sim_locations (open_pre.locations sim_T)).

(** Every logged ITSR message is the message of a signed pair, and carries
    the public key. *)
Definition ilog_ctx (pk : slh_public_key) (log : seq slh_message)
    (ilog : seq (kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf)) : Prop :=
  forall e, e \in ilog ->
    exists2 cm, cm \in log & e.2 = slh_itsr_message pk cm /\ slh_message_valid cm.

(** A cached randomizer was logged with its message. *)
Definition rand_inv (pk : slh_public_key) (log : seq slh_message)
    (ilog : seq (kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf))
    (table : chMap slh_randomizer_input (bytes 16)) : Prop :=
  (forall key R, getm table key = Some R ->
    exists random cm,
      [/\ size random = 16, key = (false, random ++ slh_frame cm),
          slh_message_valid cm & (R, slh_itsr_message pk cm) \in ilog]) /\
  ilog_ctx pk log ilog.

(** Before key generation both sides are fresh. *)
Definition sim_none (h1 : heap) : Prop :=
  (get_heap h1 sim_state_loc = None /\
      get_heap h1 (open_pre.pp_loc sim_T) = None /\
      get_heap h1 open_pre.initialized_loc = false /\
      get_heap h1 open_pre.targets_loc = [::] /\
      get_heap h1 open_pre.opened_loc = [::] /\
      get_heap h1 open_pre.revealed_loc = false /\
      get_heap h1 open_pre.done_loc = false).

(** After key generation the endpoint keys are the table filled from the
    WOTS secrets of the simulator and the FORS secrets of the game. *)
Definition sim_some (keys : shrincs_slh_secret_table) (pk : slh_public_key)
    (h1 : heap) ilog table : Prop :=
  match get_heap h1 sim_state_loc with
  | None => False
  | Some (kW, (ys, pk')) =>
      let xs := get_heap h1 open_pre.targets_loc in
      (pk' = pk /\ keys = slh_keys kW xs /\ size kW = size slh_wots_sched /\
          size xs = size slh_fors_sched /\
          ys = [seq th_eval sim_T pk.1 tx.1 (shrincs_fors_dspr_encode tx.2)
                | tx <- zip slh_fors_ts xs] /\
          get_heap h1 (open_pre.pp_loc sim_T) = Some pk.1 /\
          get_heap h1 open_pre.initialized_loc = true /\
          get_heap h1 open_pre.revealed_loc = true /\
          get_heap h1 open_pre.done_loc = false /\
          pk.2 = slh_model_root pk.1 keys /\
          {subset get_heap h1 open_pre.opened_loc <= slh_ilog_slots ilog} /\
          rand_inv pk (get_heap h1 slh_log_loc) ilog table)
  end.

Definition sim_inv : precond := fun '(h0, h1) =>
  heap_ignore sim_private (h0, h1) /\
  get_heap h0 slh_log_loc = get_heap h1 slh_log_loc /\
  get_heap h0 slh_count_loc = get_heap h1 slh_count_loc /\
  get_heap h0 slh_done_loc = get_heap h1 slh_done_loc /\
  get_heap h0 slh_randomizers_loc = get_heap h1 slh_randomizers_loc /\
  get_heap h0 slh_itsr_log_loc = get_heap h1 slh_itsr_log_loc /\
  get_heap h0 itsr.itsr_count_loc = get_heap h1 itsr.itsr_count_loc /\
  get_heap h0 itsr.itsr_done_loc = get_heap h1 itsr.itsr_done_loc /\
  match get_heap h0 slh_state_loc with
      | None => sim_none h1 /\ get_heap h0 slh_randomizers_loc = emptym /\
          get_heap h0 slh_itsr_log_loc = [::]
      | Some (keys, pk) =>
          sim_some keys pk h1 (get_heap h0 slh_itsr_log_loc)
            (get_heap h0 slh_randomizers_loc)
      end.

Arguments sim_inv : simpl never.

Lemma sim_inv_empty : sim_inv (empty_heap, empty_heap).
Proof.
rewrite /sim_inv /sim_private.
split; first exact: heap_ignore_empty.
rewrite !get_empty_heap.
do 7 (split; first by []).
rewrite /sim_none.
by repeat split.
Qed.

Lemma sim_private_notin (l : Location) :
  l.1 \notin domm slh_cover_locations ->
  l.1 \notin domm (unionm sim_locations (open_pre.locations sim_T)) ->
  l.1 \notin domm sim_private.
Proof.
move=> n0 n1.
rewrite /sim_private domm_union in_fsetU negb_or.
by apply/andP.
Qed.

Lemma sim_INV :
  INV' slh_cover_locations (unionm sim_locations (open_pre.locations sim_T))
    sim_inv.
Proof.
move=> h0 h1; split.
- move=> [hh _] l n0 n1.
  apply: hh.
  exact: sim_private_notin.
- move=> hI l v n0 n1.
  have n := sim_private_notin l n0 n1.
  have hneq : forall l', fhas sim_private l' -> l'.1 != l.1.
  { move=> l' hl; apply/negP => /eqP e.
    move: n; rewrite -e.
    by rewrite (fhas_in _ _ hl). }
  have gs : forall (l' : Location) (h : heap), fhas sim_private l' ->
      get_heap (set_heap h l v) l' = get_heap h l'.
  { move=> l' h hl.
    by rewrite get_set_heap_neq ?hneq. }
  have e1 : fhas sim_private slh_state_loc by rewrite /sim_private; fmap_solve.
  have e2 : fhas sim_private slh_log_loc by rewrite /sim_private; fmap_solve.
  have e3 : fhas sim_private slh_count_loc by rewrite /sim_private; fmap_solve.
  have e4 : fhas sim_private slh_done_loc by rewrite /sim_private; fmap_solve.
  have e5 : fhas sim_private slh_randomizers_loc by rewrite /sim_private; fmap_solve.
  have e6 : fhas sim_private slh_itsr_log_loc by rewrite /sim_private; fmap_solve.
  have e7 : fhas sim_private itsr.itsr_count_loc by rewrite /sim_private; fmap_solve.
  have e8 : fhas sim_private itsr.itsr_done_loc by rewrite /sim_private; fmap_solve.
  have e9 : fhas sim_private sim_state_loc by rewrite /sim_private; fmap_solve.
  have e10 : fhas sim_private (open_pre.pp_loc sim_T) by rewrite /sim_private; fmap_solve.
  have e11 : fhas sim_private open_pre.initialized_loc by rewrite /sim_private; fmap_solve.
  have e12 : fhas sim_private open_pre.targets_loc by rewrite /sim_private; fmap_solve.
  have e13 : fhas sim_private open_pre.opened_loc by rewrite /sim_private; fmap_solve.
  have e14 : fhas sim_private open_pre.revealed_loc by rewrite /sim_private; fmap_solve.
  have e15 : fhas sim_private open_pre.done_loc by rewrite /sim_private; fmap_solve.
  move: hI.
  rewrite /sim_inv => [[hh rest]].
  split; first exact: (put_pre_cond_heap_ignore l v sim_private h0 h1 hh).
  rewrite !(gs _ _ e1) !(gs _ _ e2) !(gs _ _ e3) !(gs _ _ e4) !(gs _ _ e5)
    !(gs _ _ e6) !(gs _ _ e7) !(gs _ _ e8).
  rewrite /sim_none /sim_some.
  rewrite !(gs _ _ e9) !(gs _ _ e10) !(gs _ _ e11) !(gs _ _ e12)
    !(gs _ _ e13) !(gs _ _ e14) !(gs _ _ e15) !(gs _ _ e2).
  exact: rest.
Qed.
