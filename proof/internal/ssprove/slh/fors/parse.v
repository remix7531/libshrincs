(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.parse

    The literal parse of an accepted stateless forgery into the FORS part the
    witnesses of the FORS hops read: the message digest, the hypertree
    coordinates of the instance and the decoded FORS signature. The parse is
    the one of [shrincs_slh_forgery_case]. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs Require Import spec schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.slh Require Import params instance model.address
  model.fors model.signature bridge.digest bridge.digits bridge.model
  bridge.table bridge.verify hypertree.forgery.

#[local] Open Scope nat_scope.

(** The pieces of a parsed forgery: indices, instance, FORS signature. *)
Definition slh_fors_parse (pk : Bytes 16 * Bytes 16) (cm : seq UInt8 * seq UInt8)
    (signature : seq UInt8) :
    option (shrincs_slh_coord * shrincs_slh_fors_indices *
      shrincs_slh_byte_fors_signature) :=
  if size cm.1 <= 255 then
    let framed := int_to_bytes (uint U8 0) 1 ++
      int_to_bytes (uint U8 (size cm.1)) 1 ++ cm.1 ++ cm.2 in
    if (size signature == SPHX_SIGNATURE_SIZE) &&
        Z.leb (Z.of_nat (size framed)) (Z.sub (Z.pow 2 61) 49) then
      let R := slice signature 0 16 in
      let: (digest, tree, leaf) := slh_dsa_digest_message R pk.1 pk.2 framed in
      Some ((0, Z.to_nat (wunsigned tree), Z.to_nat (wunsigned leaf)),
        shrincs_slh_sha256_fors_indices digest,
        shrincs_slh_decode_fors (slice signature 16 FORS_SIGNATURE_SIZE))
    else None
  else None.

(** The instance of a parse is a hypertree leaf. *)
Lemma slh_fors_parse_range pk cm signature a indices fs :
  slh_fors_parse pk cm signature = Some (a, indices, fs) ->
  a.1.1 = 0 /\ a.1.2 < 2 ^ 36 /\ a.2 < 2 ^ 9.
Proof.
rewrite /slh_fors_parse.
case hs: (size cm.1 <= 255); last by [].
cbv zeta.
case hc: ((size signature == SPHX_SIGNATURE_SIZE) && _); last by [].
case hd: (slh_dsa_digest_message _ _ _ _) => [[d tr] lf].
cbv iota.
move=> [<- _ _] /=.
have [htr hlf] := shrincs_slh_digest_ranges hd.
split; first by [].
split.
- apply: shrincs_slh_Z_to_nat_lt.
  by change (Z.of_nat 36) with 36%Z.
- apply: shrincs_slh_Z_to_nat_lt.
  by change (Z.of_nat 9) with 9%Z.
Qed.
