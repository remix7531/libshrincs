(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.digits

    The literal WOTS-TW encoder appends the three big-endian checksum digits
    to the message nibbles. Every chain position is below sixteen. *)

From mathcomp Require Import boot order algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs Require Import spec.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.lib.chain Require Import core.
From Stdlib Require Import Lia.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Definition shrincs_slh_checksum_digits (checksum : nat) : seq nat :=
  [:: (checksum %/ 256) %% 16; (checksum %/ 16) %% 16; checksum %% 16].

Lemma shrincs_slh_spec_digits_eq (message : Bytes 16) :
  wots_tw_message_to_indexes message =
  nibbles message ++ shrincs_slh_checksum_digits (480 - sumn (nibbles message)).
Proof.
change (base_2b message 4 32 ++
  [:: ((480 - sumn (base_2b message 4 32)) %/ 256) %% 16;
      ((480 - sumn (base_2b message 4 32)) %/ 16) %% 16;
      ((480 - sumn (base_2b message 4 32)) %/ 1) %% 16] =
  nibbles message ++ shrincs_slh_checksum_digits (480 - sumn (nibbles message))).
have -> : base_2b message 4 32 = nibbles message.
{ have h := base_2b_nibbles (tval message).
  by rewrite size_tuple in h. }
by rewrite divn1.
Qed.

Lemma shrincs_slh_spec_digits_length (message : Bytes 16) :
  size (wots_tw_message_to_indexes message) = 35.
Proof.
by rewrite shrincs_slh_spec_digits_eq size_cat size_nibbles size_tuple.
Qed.

Lemma shrincs_slh_spec_digits_range (message : Bytes 16) :
  all (fun d => d < 16) (wots_tw_message_to_indexes message).
Proof.
rewrite shrincs_slh_spec_digits_eq all_cat nibbles_lt /=.
by rewrite /shrincs_slh_checksum_digits /= !ltn_mod.
Qed.

Lemma shrincs_slh_checksum_value c :
  c < 4096 ->
  c = (256 * ((c %/ 256) %% 16) + 16 * ((c %/ 16) %% 16) + c %% 16)%nat.
Proof.
move=> hc.
have hq : c %/ 256 < 16 by rewrite ltn_divLR.
rewrite (modn_small hq).
have h1 := divn_eq c 16.
have h2 := divn_eq (c %/ 16) 16.
rewrite -divnMA in h2.
change (c %/ 16 = (c %/ 256 * 16 + (c %/ 16) %% 16)%nat) in h2.
rewrite !mulnE !addnE in h1 h2 *.
lia.
Qed.

Lemma shrincs_slh_checksum_decrease c c' :
  c < 4096 -> c' < 4096 -> c < c' ->
  exists2 j, j < 3 &
    nth 0 (shrincs_slh_checksum_digits c) j <
    nth 0 (shrincs_slh_checksum_digits c') j.
Proof.
move=> hc hc' hlt.
case: (ltnP ((c %/ 256) %% 16) ((c' %/ 256) %% 16)) => h0.
- by exists 0.
- case: (ltnP ((c %/ 16) %% 16) ((c' %/ 16) %% 16)) => h1.
  + by exists 1.
  + case: (ltnP (c %% 16) (c' %% 16)) => h2.
    * by exists 2.
    * have hv := shrincs_slh_checksum_value hc.
      have hv' := shrincs_slh_checksum_value hc'.
      move/leP: h0 => h0; move/leP: h1 => h1; move/leP: h2 => h2.
      move/ltP: hlt => hlt.
      rewrite !mulnE !addnE in hv hv'.
      lia.
Qed.

Lemma shrincs_slh_message_sum_bound (message : Bytes 16) :
  sumn (nibbles message) <= 480.
Proof.
have h := sumn_all_leq 15 (nibbles message) (nibbles_lt (tval message)).
by rewrite size_nibbles size_tuple in h.
Qed.

Lemma shrincs_slh_spec_digits_decrease (message message' : Bytes 16) :
  message != message' ->
  exists2 i, i < 35 &
    nth 0 (wots_tw_message_to_indexes message) i <
    nth 0 (wots_tw_message_to_indexes message') i.
Proof.
move=> hne.
have hsize : size (nibbles message) = size (nibbles message').
{ by rewrite !size_nibbles !size_tuple. }
have lift :
    (exists2 i, i < size (nibbles message) &
      nth 0 (nibbles message) i < nth 0 (nibbles message') i) ->
    exists2 i, i < 35 &
      nth 0 (wots_tw_message_to_indexes message) i <
      nth 0 (wots_tw_message_to_indexes message') i.
{ move=> [i hi hd].
  have hi32 : i < 32 by move: hi; rewrite size_nibbles size_tuple.
  exists i; first by apply: (ltn_trans hi32).
  by rewrite !shrincs_slh_spec_digits_eq !nth_cat !size_nibbles !size_tuple hi32. }
case: (ltngtP (sumn (nibbles message)) (sumn (nibbles message'))) => hs.
- (* A smaller message sum supplies a decreasing message digit. *)
  apply: lift.
  exact: ltn_sumn_exists_lt hsize hs.
- (* A larger message sum supplies a decreasing checksum digit. *)
  have hb := shrincs_slh_message_sum_bound message.
  have hb' := shrincs_slh_message_sum_bound message'.
  have hc : 480 - sumn (nibbles message) < 4096.
  { by apply: (leq_ltn_trans (leq_subr _ _)). }
  have hc' : 480 - sumn (nibbles message') < 4096.
  { by apply: (leq_ltn_trans (leq_subr _ _)). }
  have hcs : 480 - sumn (nibbles message) < 480 - sumn (nibbles message').
  { apply/ltP.
    move/leP: hb => hb; move/leP: hb' => hb'; move/ltP: hs => hs.
    rewrite !subnE; lia. }
  have [j hj hd] := shrincs_slh_checksum_decrease hc hc' hcs.
  exists (32 + j)%nat.
  + by rewrite -[35]/(32 + 3)%nat ltn_add2l.
  + rewrite !shrincs_slh_spec_digits_eq !nth_cat !size_nibbles !size_tuple.
    have hge : (32 + j < 16.*2)%nat = false by rewrite ltnNge leq_addr.
    rewrite hge /=.
    change (nth 0 (shrincs_slh_checksum_digits (480 - sumn (nibbles message)))
      (32 + j - 32) <
      nth 0 (shrincs_slh_checksum_digits (480 - sumn (nibbles message')))
        (32 + j - 32)).
    by rewrite addKn.
- (* Equal sums and distinct messages force a decreasing message digit. *)
  apply: lift.
  apply: eq_sumn_exists_lt hsize hs _.
  move=> /nibbles_inj /val_inj he.
  by rewrite he eqxx in hne.
Qed.
