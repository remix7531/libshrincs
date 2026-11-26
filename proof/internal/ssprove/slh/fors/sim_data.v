(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_data

    The static OpenPRE instance of the FORS secrets: one target per FORS
    leaf, in the order of the flat slot, with the byte encoding of the
    public DSPR game. The count, the order and the freshness of the tweaks
    are proved over the folded sizes. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table games fors.classes fors.leaf_hop fors.sim_keys.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.

Local Opaque slh_fors_instance_count expn.

(** The leaf tweak of a flat slot. *)
Definition slh_fors_slot_tweak (j : nat) : tweak :=
  slh_fors_tweak (slh_fors_inst (j %/ slh_fors_span)) 0 (j %% slh_fors_span).

(** The targets of the OpenPRE game: every FORS leaf, in slot order. *)
Definition slh_fors_ts : seq tweak :=
  [seq slh_fors_slot_tweak j
    | j <- iota 0 (slh_fors_instance_count * slh_fors_span)].

Lemma size_slh_fors_ts :
  size slh_fors_ts = slh_fors_instance_count * slh_fors_span.
Proof. by rewrite /slh_fors_ts size_map size_iota. Qed.

Lemma slh_fors_ts_size_sched : size slh_fors_ts = size slh_fors_sched.
Proof. by rewrite size_slh_fors_ts size_slh_fors_sched. Qed.

Lemma slh_fors_pow_gen (a b c : nat) :
  expn 2 45 = a * b -> expn 2 45 * 10 * c = a * b * (10 * c).
Proof. by move=> ->; rewrite mulnA. Qed.

(** Kept free of numeral rewriting: the powers are never evaluated. *)
Lemma slh_fors_secret_count_eq :
  slh_fors_secret_count = slh_fors_instance_count * slh_fors_span.
Proof.
have e45 : expn 2 45 = expn 2 36 * expn 2 9 := expnD 2 36 9.
have h9 : slh_xmss_height = 9 := erefl.
have h := slh_fors_pow_gen (expn 2 36) (expn 2 9) (expn 2 13) e45.
rewrite slh_fors_instance_count_eq h9.
exact: h.
Qed.

Lemma slh_fors_ts_budget : size slh_fors_ts <= slh_fors_secret_count.
Proof.
rewrite slh_fors_secret_count_eq size_slh_fors_ts.
exact: leqnn.
Qed.

Lemma slh_fors_slot_tweak_class j : slh_fors_leaf_class (slh_fors_slot_tweak j).
Proof. exact: slh_fors_leaf_tweak_class. Qed.

Lemma slh_fors_ts_class : all slh_fors_leaf_class slh_fors_ts.
Proof.
apply/allP => t /mapP [j _ ->].
exact: slh_fors_slot_tweak_class.
Qed.

Lemma slh_fors_slot_tweak_inj j j' :
  j < slh_fors_instance_count * slh_fors_span ->
  j' < slh_fors_instance_count * slh_fors_span ->
  slh_fors_slot_tweak j = slh_fors_slot_tweak j' -> j = j'.
Proof.
move=> hj hj' he.
exact: (slh_fors_leaf_call_inj emptym j j' hj hj' he).
Qed.

Lemma slh_fors_ts_uniq : uniq slh_fors_ts.
Proof.
rewrite /slh_fors_ts.
apply: slh_uniq_map_iota.
exact: slh_fors_slot_tweak_inj.
Qed.

Lemma shrincs_fors_dspr_encode_inj (x y : dspr.node) :
  shrincs_fors_dspr_encode x = shrincs_fors_dspr_encode y -> x = y.
Proof. exact: val_inj. Qed.
