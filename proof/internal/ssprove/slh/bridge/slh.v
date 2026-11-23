(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.slh

    SLH signing and verification agree on the framed message, randomizer,
    digest coordinates and fixed-width FORS/hypertree signature fields. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia.
From Shrincs Require Import spec.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.slh Require Import bridge.nodes bridge.xmss
  bridge.digest bridge.fors bridge.hypertree.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma shrincs_slh_spec_prf_message_domain sk random message R :
  PRF_msg_sl sk random message = Some R ->
  (Z.of_nat (size message) <= 2^61 - 81)%Z.
Proof.
rewrite /PRF_msg_sl /hmac_sha256 size_tuple size_cat size_tuple.
case: ifP => [/andP [_ /Z.leb_le hlen] | _]; last discriminate.
move=> _.
rewrite addnE Znat.Nat2Z.inj_add in hlen.
lia.
Qed.

Lemma shrincs_slh_spec_prf_message_total sk random message :
  (Z.of_nat (size message) <= 2^61 - 81)%Z ->
  exists R, PRF_msg_sl sk random message = Some R.
Proof.
move=> hlen.
rewrite /PRF_msg_sl /hmac_sha256 size_tuple size_cat size_tuple.
have hfit : Z.leb (Z.of_nat (16 + size message)) (2^61 - 65) = true.
{ apply Z.leb_le.
  rewrite addnE Znat.Nat2Z.inj_add.
  lia. }
rewrite hfit.
eexists; reflexivity.
Qed.

Lemma shrincs_slh_spec_sign_total message ctx sk sk_prf pk root random :
  size ctx <= 255 ->
  (Z.of_nat (size (int_to_bytes (uint U8 0) 1 ++
    int_to_bytes (uint U8 (size ctx)) 1 ++ ctx ++ message)) <= 2^61 - 81)%Z ->
  exists signature, slh_dsa_sign message ctx sk sk_prf pk root random = Some signature.
Proof.
move=> hctx hlen.
rewrite /slh_dsa_sign hctx.
have [R hr] := shrincs_slh_spec_prf_message_total sk_prf
  (if random is Some r then r else pk) hlen.
rewrite hr.
case: slh_dsa_digest_message => [[md tree] leaf].
have [fs hf] := shrincs_slh_spec_fors_total md sk pk (uint U8 0) tree leaf.
rewrite hf.
have [hs hh] := shrincs_slh_spec_hypertree_total
  (fors_pubkey_from_sig fs md pk (uint U8 0) tree leaf) sk pk tree leaf.
rewrite hh.
eexists; reflexivity.
Qed.

Local Opaque xmss_node PRF_msg_sl slh_dsa_digest_message fors_sign
  fors_pubkey_from_sig hypertree_sign hypertree_verify.

Lemma shrincs_slh_spec_correct message ctx sk sk_prf pk root random signature :
  xmss_node sk (uint U32 0) (uint U32 SPHX_XMSS_HEIGHT) pk
    (uint U8 (SPHX_LAYER_COUNT - 1)) (uint U64 0) = Some root ->
  slh_dsa_sign message ctx sk sk_prf pk root random = Some signature ->
  slh_dsa_verify message signature ctx pk root = true.
Proof.
move=> hroot.
rewrite /slh_dsa_sign.
case hctx: (size ctx <= 255); last discriminate.
set framed := int_to_bytes (uint U8 0) 1 ++
  int_to_bytes (uint U8 (size ctx)) 1 ++ ctx ++ message.
case hr: (PRF_msg_sl _ _ _) => [R|]; last discriminate.
case hd: (slh_dsa_digest_message _ _ _ _) => [[md tree] leaf].
case hf: (fors_sign _ _ _ _ _ _) => [fs|]; last discriminate.
case hh: (hypertree_sign _ _ _ _ _) => [hs|]; last discriminate.
move=> hsig.
have he := congr1 (@odflt _ (zeros SPHX_SIGNATURE_SIZE)) hsig.
change ([tuple of R ++ fs ++ hs] = signature) in he.
have hlen := shrincs_slh_spec_prf_message_domain hr.
have hbound : Z.leb (Z.of_nat (size framed)) (2^61 - 49) = true.
{ apply Z.leb_le; lia. }
rewrite /slh_dsa_verify hctx size_tuple eqxx -he.
change ((if Z.leb (Z.of_nat (size framed)) (2^61 - 49) then
  let R' := slice (R ++ fs ++ hs) 0 16 in
  let fs' := slice (R ++ fs ++ hs) 16 FORS_SIGNATURE_SIZE in
  let hs' := slice (R ++ fs ++ hs) (16 + FORS_SIGNATURE_SIZE) HYPERTREE_SIGNATURE_SIZE in
  let: (md', tree', leaf') := slh_dsa_digest_message R' pk root framed in
  hypertree_verify (fors_pubkey_from_sig fs' md' pk (uint U8 0) tree' leaf')
    hs' pk tree' leaf' root
  else false) = true).
rewrite hbound slice_cat_head.
have hfs : slice (R ++ fs ++ hs) 16 FORS_SIGNATURE_SIZE = fs.
{ change (slice (R ++ fs ++ hs) (16+0) FORS_SIGNATURE_SIZE = fs).
  by rewrite slice_cat_tail slice_cat_head. }
have hhs : slice (R ++ fs ++ hs) (16 + FORS_SIGNATURE_SIZE) HYPERTREE_SIGNATURE_SIZE = hs.
{ change (slice (R ++ fs ++ hs) (16+(FORS_SIGNATURE_SIZE+0)) HYPERTREE_SIGNATURE_SIZE = hs).
  by rewrite !slice_cat_tail slice_all. }
cbn zeta.
rewrite hfs hhs hd.
have hb := shrincs_slh_spec_digest_range R pk root framed.
change (let: (_, t, l) := slh_dsa_digest_message R pk root framed in
  (0 <= wunsigned t < 2^36)%Z /\ (0 <= wunsigned l < 2^9)%Z) in hb.
rewrite hd in hb.
have hv := shrincs_slh_spec_hypertree_correct hb.1 hh.
have hroot' : shrincs_slh_spec_xmss_honest_node sk pk (uint U8 4) (uint U64 0) 9 0 = root.
{ by rewrite /shrincs_slh_spec_xmss_honest_node hroot. }
by rewrite hroot' in hv.
Qed.
