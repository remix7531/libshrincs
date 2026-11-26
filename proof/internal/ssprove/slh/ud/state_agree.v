(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.state_agree

    Two tables that agree in the sense of [ud.agree] give the same root, the
    same signatures and the same view in the hybrids [s+1] and [s]. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt Lia.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  bridge.digest bridge.model model.merkle model.xmss model.fors model.hypertree
  bridge.table games ud.model ud.games ud.correct ud.agree ud.fors_eq.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Section State.
Context (s : nat) (pp : bytes 16) (keysG keysR : shrincs_slh_secret_table).
Context (hs : s < slh_chain_base.-1).
Context (hK : forall a i, getm keysR (shrincs_slh_fors_prf_address a i) =
  getm keysG (shrincs_slh_fors_prf_address a i)).

Local Abbreviation YG := (ud_lookup keysG).
Local Abbreviation YR := (ud_lookup keysR).

Lemma ud_msg0_agree idx :
  ud_msg s.+1 YR keysR pp 0 idx = ud_msg s YG keysG pp 0 idx.
Proof.
exact: (fors_public_eq pp hK).
Qed.

Lemma ud_msg_agree_state :
  all_agree s pp YG YR keysG keysR ->
  forall l idx, ud_msg s.+1 YR keysR pp l idx = ud_msg s YG keysG pp l idx.
Proof.
move=> hag.
exact: (@ud_msg_agree s pp YG YR keysG keysR hs ud_msg0_agree hag).
Qed.

Lemma ud_root_agree_state :
  all_agree s pp YG YR keysG keysR ->
  ud_root s.+1 YR keysR pp = ud_root s YG keysG pp.
Proof.
move=> hag.
rewrite /ud_root.
have e : ud_msg s.+1 YR keysR pp 4 = ud_msg s YG keysG pp 4
  by apply: boolp.funext => x; exact: (ud_msg_agree_state hag 4 x).
rewrite e.
apply: (@ud_xnode_agree s pp YG YR keysG keysR hs).
move=> q.
exact: hag.
Qed.

Lemma ud_view_agree_state :
  all_agree s pp YG YR keysG keysR ->
  slh_ud_view s.+1 keysR pp = slh_ud_view s keysG pp.
Proof.
move=> hag.
apply: boolp.funext => a.
rewrite /slh_ud_view.
have hm := ud_msg_agree_state hag a.1.1 (a.1.2 * 2 ^ slh_xmss_height + a.2).
rewrite hm.
have hka : key_agree s pp YG YR keysG keysR a
    (ud_msg s YG keysG pp a.1.1 (a.1.2 * 2 ^ slh_xmss_height + a.2))
  := hag a.1.1 a.1.2 a.2.
rewrite (@ud_ends_agree s pp YG YR keysG keysR hs a _ hka).
rewrite (@ud_wots_sign_agree s pp YG YR keysG keysR a _ hka).
reflexivity.
Qed.

Lemma ud_hypertree_sign_agree_state index m :
  all_agree s pp YG YR keysG keysR ->
  m = ud_msg s YG keysG pp 0 index ->
  ud_hypertree_sign s.+1 YR keysR pp index m =
  ud_hypertree_sign s YG keysG pp index m.
Proof.
move=> hag hm.
apply: val_inj.
exact: (@ud_layers_sign_agree s pp YG YR keysG keysR hs ud_msg0_agree
  slh_layer_count 0 index m hag hm).
Qed.

Lemma ud_sign_tail ti li indices :
  li < expn 2 slh_xmss_height ->
  all_agree s pp YG YR keysG keysR ->
  ud_hypertree_sign s.+1 YR keysR pp (ti * 2 ^ slh_xmss_height + li)
    (shrincs_slh_fors_recover shrincs_slh_table pp (0, ti, li) indices
      (shrincs_slh_fors_sign shrincs_slh_table pp keysG (0, ti, li) indices)) =
  ud_hypertree_sign s YG keysG pp (ti * 2 ^ slh_xmss_height + li)
    (shrincs_slh_fors_recover shrincs_slh_table pp (0, ti, li) indices
      (shrincs_slh_fors_sign shrincs_slh_table pp keysG (0, ti, li) indices)).
Proof.
move=> hli hag.
apply: ud_hypertree_sign_agree_state => //.
rewrite shrincs_slh_fors_correct.
have e1 : (ti * 2 ^ slh_xmss_height + li) %/ expn 2 slh_xmss_height = ti.
{ by rewrite divnMDl ?expn_gt0 // divn_small // addn0. }
have e2 : (ti * 2 ^ slh_xmss_height + li) %% expn 2 slh_xmss_height = li.
{ by rewrite modnMDl modn_small. }
change (shrincs_slh_fors_public shrincs_slh_table pp keysG (0, ti, li) =
  shrincs_slh_fors_public shrincs_slh_table pp keysG
    (0, (ti * 2 ^ slh_xmss_height + li) %/ expn 2 slh_xmss_height,
        (ti * 2 ^ slh_xmss_height + li) %% expn 2 slh_xmss_height)).
rewrite e1 e2.
reflexivity.
Qed.

Lemma ud_model_sign_agree_state pk cm R :
  pk.1 = pp ->
  all_agree s pp YG YR keysG keysR ->
  slh_ud_model_sign s.+1 keysR pk cm R = slh_ud_model_sign s keysG pk cm R.
Proof.
move=> hpk hag.
rewrite /slh_ud_model_sign.
move: (shrincs_slh_spec_digest_range R pk.1 pk.2 (slh_frame cm)).
case hdig: (slh_dsa_digest_message R pk.1 pk.2 (slh_frame cm))
  => [[md tree] leaf] hr.
cbv zeta.
have hli : Z.to_nat (wunsigned leaf) < expn 2 slh_xmss_height.
{ case: hr => _ [h0 h1].
  apply/ltP.
  change (Z.to_nat (wunsigned leaf) < 512)%coq_nat.
  lia. }
rewrite hpk.
rewrite (fors_sign_eq pp hK).
rewrite (ud_sign_tail (Z.to_nat (wunsigned tree))
  (shrincs_slh_sha256_fors_indices md) hli hag).
reflexivity.
Qed.

End State.
