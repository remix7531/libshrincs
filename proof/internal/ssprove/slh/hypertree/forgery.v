(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.hypertree.forgery

    The first inconsistent node of an accepted forged signature, computed from
    the literal bytes. The typed model recovers the same nodes as the literal
    verifier, so the classification of the hypertree applies to every
    accepted signature whose public root is the honest one. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia.
From Shrincs Require Import spec schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.slh Require Import params instance model.address
  model.wots model.merkle model.xmss model.fors model.hypertree model.signature
  bridge.digest bridge.digits bridge.wots bridge.model bridge.table
  bridge.verify hypertree.layer hypertree.classify.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Definition shrincs_slh_forgery_case (keys : shrincs_slh_secret_table) (pk : Bytes 16 * Bytes 16)
    (cm : seq UInt8 * seq UInt8) (signature : seq UInt8) :
    option (slh_case shrincs_slh_table) :=
  if size cm.1 <= 255 then
    let framed := int_to_bytes (uint U8 0) 1 ++
      int_to_bytes (uint U8 (size cm.1)) 1 ++ cm.1 ++ cm.2 in
    if (size signature == SPHX_SIGNATURE_SIZE) &&
        Z.leb (Z.of_nat (size framed)) (Z.sub (Z.pow 2 61) 49) then
      let R := slice signature 0 16 in
      let: (digest, tree, leaf) := slh_dsa_digest_message R pk.1 pk.2 framed in
      let a := (0, Z.to_nat (wunsigned tree), Z.to_nat (wunsigned leaf)) in
      let fs := shrincs_slh_decode_fors (slice signature 16 FORS_SIGNATURE_SIZE) in
      let node := shrincs_slh_fors_recover shrincs_slh_sha256 pk.1 a
        (shrincs_slh_sha256_fors_indices digest) fs in
      let hs := shrincs_slh_decode_hypertree
        (slice signature (16 + FORS_SIGNATURE_SIZE) HYPERTREE_SIGNATURE_SIZE) in
      @shrincs_slh_ht_case shrincs_slh_table pk.1 keys
        (shrincs_slh_fors_public shrincs_slh_table pk.1 keys a) 0
        (shrincs_slh_digest_index tree leaf) node (tval hs)
    else None
  else None.

(** The digit antichain of the stateless encoder. *)
Lemma shrincs_slh_table_antichain : forall m M : Bytes 16, m != M ->
  exists i : 'I_slh_chain_count,
    nat_of_ord (tnth (slh_encode shrincs_slh_table m) i) <
    nat_of_ord (tnth (slh_encode shrincs_slh_table M) i).
Proof.
move=> m M hne.
have [i hi hlt] := shrincs_slh_spec_digits_decrease hne.
exists (Ordinal hi).
rewrite /shrincs_slh_table /= /shrincs_slh_sha256_digits !tnth_mktuple /=.
exact: hlt.
Qed.

Local Opaque shrincs_slh_merkle_recover.

Lemma shrincs_slh_table_xmss_recover_eq pp a m
    (c : shrincs_slh_xmss_signature shrincs_slh_table) :
  shrincs_slh_xmss_recover shrincs_slh_table pp a m c =
  shrincs_slh_xmss_recover shrincs_slh_sha256 pp a m c.
Proof.
unfold shrincs_slh_xmss_recover.
have e1 : shrincs_slh_xmss_hash shrincs_slh_table pp a =
    shrincs_slh_xmss_hash shrincs_slh_sha256 pp a := erefl.
have e2 : shrincs_slh_wots_recover shrincs_slh_table pp a m c.1 =
    shrincs_slh_wots_recover shrincs_slh_sha256 pp a m c.1 := erefl.
by rewrite e1 e2.
Qed.

Lemma shrincs_slh_table_layers_recover_eq (sg : seq (shrincs_slh_xmss_signature
    shrincs_slh_table)) :
  forall pp layer idx m,
  shrincs_slh_layers_recover shrincs_slh_table pp layer idx m sg =
  shrincs_slh_layers_recover shrincs_slh_sha256 pp layer idx m sg.
Proof.
elim: sg => [|c sg ih] pp layer idx m.
- reflexivity.
- cbn [shrincs_slh_layers_recover].
  rewrite shrincs_slh_table_xmss_recover_eq.
  exact: ih.
Qed.

Lemma shrincs_slh_table_recover_eq pp idx m
    (sg : shrincs_slh_hypertree_signature shrincs_slh_table) :
  shrincs_slh_hypertree_recover shrincs_slh_table pp idx m sg =
  shrincs_slh_hypertree_recover shrincs_slh_sha256 pp idx m sg.
Proof. exact: shrincs_slh_table_layers_recover_eq. Qed.

Lemma shrincs_slh_Z_to_nat_lt (z : Z) n :
  (0 <= z < 2 ^ Z.of_nat n)%Z -> Z.to_nat z < expn 2 n.
Proof.
move=> [h0 h1].
have h1' : (z < Z.of_nat (expn 2 n))%Z by rewrite Z_of_nat_expn2.
apply/ltP/Znat.Nat2Z.inj_lt.
rewrite Znat.Z2Nat.id //.
Qed.

Lemma shrincs_slh_index_bound t l :
  t < expn 2 36 -> l < expn 2 9 ->
  addn (muln t 512) l < expn 2 (muln slh_xmss_height slh_layer_count).
Proof.
move=> ht hl.
have h512 : expn 2 9 = 512 by [].
have e : expn 2 (muln slh_xmss_height slh_layer_count) = muln (expn 2 36) (expn 2 9).
{ by rewrite -expnD. }
rewrite e h512.
rewrite h512 in hl.
apply: leq_trans (_ : muln t.+1 512 <= muln (expn 2 36) 512).
- by rewrite mulSn addnC ltn_add2r.
- exact: leq_mul ht (leqnn 512).
Qed.

Lemma shrincs_slh_digest_ranges R pk root message d tree leaf :
  slh_dsa_digest_message R pk root message = (d, tree, leaf) ->
  (0 <= wunsigned tree < 2 ^ 36)%Z /\ (0 <= wunsigned leaf < 2 ^ 9)%Z.
Proof.
move=> he.
move: (shrincs_slh_spec_digest_range R pk root message).
case hq: (slh_dsa_digest_message R pk root message) => [[d0 t0] l0] hr.
rewrite hq in he.
by case: he => _ <- <-.
Qed.

Lemma shrincs_slh_forgery_case_ok (keys : shrincs_slh_secret_table)
    (pk : Bytes 16 * Bytes 16) cm signature :
  pk.2 = shrincs_slh_xmss_node shrincs_slh_table pk.1 keys (4, 0, 0)
    slh_xmss_height 0 ->
  slh_dsa_verify cm.2 signature cm.1 pk.1 pk.2 ->
  match shrincs_slh_forgery_case keys pk cm signature with
  | Some cs => @slh_case_ok shrincs_slh_table pk.1 keys cs
  | None => True
  end.
Proof.
move=> hroot hv.
rewrite -slh_model_verify_literal in hv.
rewrite /slh_model_verify in hv.
rewrite /shrincs_slh_forgery_case.
case hs: (size cm.1 <= 255); last by [].
rewrite hs in hv.
cbv zeta in hv |- *.
case hc0: ((size signature == SPHX_SIGNATURE_SIZE) && _); last by rewrite hc0 in hv.
rewrite hc0 in hv.
case hd: (slh_dsa_digest_message (slice signature 0 16) pk.1 pk.2
  (int_to_bytes (ws:=U8) (uint U8 0) 1 ++
   int_to_bytes (ws:=U8) (uint U8 (size cm.1)) 1 ++ cm.1 ++ cm.2))
  => [[digest tree] leaf].
rewrite hd in hv.
cbv iota in hv |- *.
have [htr hlf] := shrincs_slh_digest_ranges hd.
have ht36 : Z.to_nat (wunsigned tree) < expn 2 36.
{ apply: shrincs_slh_Z_to_nat_lt.
  by change (Z.of_nat 36) with 36%Z. }
have hl9 : Z.to_nat (wunsigned leaf) < expn 2 9.
{ apply: shrincs_slh_Z_to_nat_lt.
  by change (Z.of_nat 9) with 9%Z. }
have hi := shrincs_slh_index_bound ht36 hl9.
move/eqP: hv => hrec.
set a0 := (0, Z.to_nat (wunsigned tree), Z.to_nat (wunsigned leaf)) in hrec |- *.
set idx := shrincs_slh_digest_index tree leaf in hi hrec |- *.
set node := shrincs_slh_fors_recover shrincs_slh_sha256 pk.1 a0
  (shrincs_slh_sha256_fors_indices digest)
  (shrincs_slh_decode_fors (slice signature 16 FORS_SIGNATURE_SIZE)) in hrec |- *.
set hts := shrincs_slh_decode_hypertree
  (slice signature (16 + FORS_SIGNATURE_SIZE) HYPERTREE_SIGNATURE_SIZE) in hrec |- *.
set M0 := shrincs_slh_fors_public shrincs_slh_table pk.1 keys a0.
have hrec' : shrincs_slh_hypertree_recover shrincs_slh_table pk.1 idx node hts =
    shrincs_slh_xmss_node shrincs_slh_table pk.1 keys (4, 0, 0) slh_xmss_height 0
  := etrans (shrincs_slh_table_recover_eq pk.1 idx node hts) (etrans hrec hroot).
have hc := @shrincs_slh_hypertree_case_ok shrincs_slh_table pk.1 keys
  shrincs_slh_table_antichain M0 idx node hts hi hrec'.
move: hc.
case: (@shrincs_slh_ht_case shrincs_slh_table pk.1 keys M0 0 idx node hts) => [cs|] //.
Qed.
