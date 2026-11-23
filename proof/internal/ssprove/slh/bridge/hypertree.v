(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.hypertree

    The five literal XMSS layers carry their recovered messages and consume
    nine tree-index bits each. The final layer recovers the key-generation root. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia.
From Shrincs Require Import spec.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.slh Require Import bridge.xmss.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Definition shrincs_slh_spec_xmss_signature message sk leaf pk layer tree :=
  odflt (zeros SPHX_XMSS_SIGNATURE_SIZE) (xmss_sign message sk leaf pk layer tree).

Lemma shrincs_slh_spec_xmss_signature_eq message sk leaf pk layer tree :
  xmss_sign message sk leaf pk layer tree =
    Some (shrincs_slh_spec_xmss_signature message sk leaf pk layer tree).
Proof.
have hi := wunsigned_range leaf.
change (0 <= wunsigned leaf < 2^32)%Z in hi.
have [signature hs] := shrincs_slh_spec_xmss_total message sk pk layer tree hi.
rewrite wrepr_unsigned in hs.
by rewrite /shrincs_slh_spec_xmss_signature hs.
Qed.

(* Expanding a concrete signature computes whole XMSS trees; the bridge
   uses its checked equation instead. *)
Local Opaque shrincs_slh_spec_xmss_signature xmss_pubkey_from_sig
  shrincs_slh_spec_xmss_honest_node.

Lemma shrincs_slh_spec_hypertree_total message sk pk tree leaf :
  exists signature, hypertree_sign message sk pk tree leaf = Some signature.
Proof.
rewrite /hypertree_sign /SPHX_LAYER_COUNT.
cbn [iota foldl].
rewrite shrincs_slh_spec_xmss_signature_eq.
cbn beta iota zeta.
rewrite shrincs_slh_spec_xmss_signature_eq.
cbn beta iota zeta.
rewrite shrincs_slh_spec_xmss_signature_eq.
cbn beta iota zeta.
rewrite shrincs_slh_spec_xmss_signature_eq.
cbn beta iota zeta.
rewrite shrincs_slh_spec_xmss_signature_eq.
cbn beta iota zeta.
eexists; reflexivity.
Qed.

Lemma shrincs_slh_spec_tree_shift_unsigned (tree : UInt64) :
  wunsigned (wrepr U64 (wunsigned tree / 512)) = (wunsigned tree / 512)%Z.
Proof.
have ht := wunsigned_range tree.
have hpos : (0 <= wunsigned tree / 512)%Z by apply Z.div_pos; lia.
have hbound : (wunsigned tree / 512 < wbase U64)%Z.
{ apply Z.div_lt_upper_bound; lia. }
by rewrite wunsigned_repr_small.
Qed.

Lemma shrincs_slh_spec_hypertree_correct message sk pk tree leaf signature :
  (0 <= wunsigned tree < 2^36)%Z ->
  hypertree_sign message sk pk tree leaf = Some signature ->
  hypertree_verify message signature pk tree leaf
    (shrincs_slh_spec_xmss_honest_node sk pk (uint U8 4) (uint U64 0) 9 0) = true.
Proof.
move=> ht.
rewrite /hypertree_sign /SPHX_LAYER_COUNT.
cbn [iota foldl].
rewrite shrincs_slh_spec_xmss_signature_eq.
cbn beta iota zeta.
set s0 := shrincs_slh_spec_xmss_signature message sk leaf pk (uint U8 0) tree.
set m1 := xmss_pubkey_from_sig leaf s0 message pk (uint U8 0) tree.
set t1 := wrepr U64 (wunsigned tree / 512).
set l1 := wrepr U32 (wunsigned tree mod 512).
rewrite shrincs_slh_spec_xmss_signature_eq.
cbn beta iota zeta.
set s1 := shrincs_slh_spec_xmss_signature m1 sk l1 pk (uint U8 1) t1.
set m2 := xmss_pubkey_from_sig l1 s1 m1 pk (uint U8 1) t1.
set t2 := wrepr U64 (wunsigned t1 / 512).
set l2 := wrepr U32 (wunsigned t1 mod 512).
rewrite shrincs_slh_spec_xmss_signature_eq.
cbn beta iota zeta.
set s2 := shrincs_slh_spec_xmss_signature m2 sk l2 pk (uint U8 2) t2.
set m3 := xmss_pubkey_from_sig l2 s2 m2 pk (uint U8 2) t2.
set t3 := wrepr U64 (wunsigned t2 / 512).
set l3 := wrepr U32 (wunsigned t2 mod 512).
rewrite shrincs_slh_spec_xmss_signature_eq.
cbn beta iota zeta.
set s3 := shrincs_slh_spec_xmss_signature m3 sk l3 pk (uint U8 3) t3.
set m4 := xmss_pubkey_from_sig l3 s3 m3 pk (uint U8 3) t3.
set t4 := wrepr U64 (wunsigned t3 / 512).
set l4 := wrepr U32 (wunsigned t3 mod 512).
rewrite shrincs_slh_spec_xmss_signature_eq.
cbn beta iota zeta.
set s4 := shrincs_slh_spec_xmss_signature m4 sk l4 pk (uint U8 4) t4.
have hc : ((((([::] ++ s0) ++ s1) ++ s2) ++ s3) ++ s4) =
    tval (concat [tuple s0; s1; s2; s3; s4]).
{ by rewrite /concat /= !catA cats0. }
rewrite hc slice_all.
move=> he.
have hs := congr1 (@odflt _ (zeros HYPERTREE_SIGNATURE_SIZE)) he.
change (concat [tuple s0; s1; s2; s3; s4] = signature) in hs.
rewrite -hs /hypertree_verify /SPHX_LAYER_COUNT.
cbn [iota foldl].
rewrite !slice_flatten_rows.
cbn [nth].
change ((xmss_pubkey_from_sig l4 s4 m4 pk (uint U8 4) t4 ==
  shrincs_slh_spec_xmss_honest_node sk pk (uint U8 4) (uint U64 0) 9 0) = true).
have hl4 : (0 <= wunsigned l4 < 2^9)%Z.
{ rewrite /l4.
  have hmod := Z.mod_pos_bound (wunsigned t3) 512 ltac:(lia).
  have hfit : (0 <= wunsigned t3 mod 512 < wbase U32)%Z.
  { change (0 <= wunsigned t3 mod 512 < 2^32)%Z; lia. }
  rewrite (wunsigned_repr_small hfit).
  exact hmod. }
have hs4 := shrincs_slh_spec_xmss_signature_eq m4 sk l4 pk (uint U8 4) t4.
have hr4 := shrincs_slh_spec_xmss_correct_root hl4.
rewrite wrepr_unsigned in hr4.
have hr := hr4 m4 sk pk (uint U8 4) t4 s4 hs4.
rewrite hr.
have ht4 : t4 = uint U64 0.
{ rewrite /t4 /t3 /t2 /t1 !shrincs_slh_spec_tree_shift_unsigned.
  rewrite !Z.div_div; try lia.
  change (wrepr U64 (wunsigned tree / 2^36) = uint U64 0).
  by rewrite Z.div_small. }
by rewrite ht4 eqxx.
Qed.
