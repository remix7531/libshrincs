(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.model.signature

    Fixed-width row codecs connect typed signature components with the
    specification's byte tuples. Decoding checks no cryptographic property. *)

From mathcomp Require Import boot order algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs Require Import spec.
From Shrincs.internal.ssprove Require Import shape.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Definition shrincs_slh_decode_rows (m n : nat) (encoded : seq UInt8) :
    m.-tuple (Bytes n) :=
  [tuple of [seq slice encoded (i * n) n | i <- iota 0 m]].

Lemma shrincs_slh_decode_concat m n (rows : m.-tuple (Bytes n)) :
  shrincs_slh_decode_rows m n (concat rows) = rows.
Proof.
apply: eq_from_tnth => i.
rewrite !(tnth_nth (zeros n)) /shrincs_slh_decode_rows /=
  (nth_map 0) ?size_iota ?ltn_ord // nth_iota ?ltn_ord // add0n.
exact: slice_flatten_rows.
Qed.

Lemma shrincs_slh_decode_rows_nth m n encoded (i : 'I_m) :
  tnth (shrincs_slh_decode_rows m n encoded) i = slice encoded (i * n) n.
Proof.
by rewrite (tnth_nth (zeros n)) /shrincs_slh_decode_rows /=
  (nth_map 0) ?size_iota ?ltn_ord // nth_iota ?ltn_ord // add0n.
Qed.

Lemma shrincs_slh_concat_decode m n (encoded : Bytes (m * n)) :
  0 < n -> concat (shrincs_slh_decode_rows m n encoded) = encoded.
Proof.
move=> hn.
apply: val_inj.
apply: (@eq_from_nth _ (uint U8 0)); first by rewrite !size_tuple.
move=> i; rewrite size_tuple => hi.
have hrow : i %/ n < m by rewrite ltn_divLR.
have hcol : i %% n < n := ltn_pmod i hn.
rewrite /concat /= {1}(divn_eq i n) nth_flatten_rows //.
rewrite /shrincs_slh_decode_rows /= (nth_map 0) ?size_iota // nth_iota // add0n.
by rewrite nth_slice // -divn_eq.
Qed.

Definition shrincs_slh_byte_xmss_signature :=
  (35.-tuple (Bytes 16) * 9.-tuple (Bytes 16))%type.

Definition shrincs_slh_encode_xmss (signature : shrincs_slh_byte_xmss_signature) :
    Bytes SPHX_XMSS_SIGNATURE_SIZE :=
  [tuple of concat signature.1 ++ concat signature.2].

Definition shrincs_slh_decode_xmss (signature : Bytes SPHX_XMSS_SIGNATURE_SIZE) :
    shrincs_slh_byte_xmss_signature :=
  (shrincs_slh_decode_rows 35 16 (slice signature 0 560),
    shrincs_slh_decode_rows 9 16 (slice signature 560 144)).

Lemma shrincs_slh_decode_encode_xmss :
  cancel shrincs_slh_encode_xmss shrincs_slh_decode_xmss.
Proof.
move=> [wots auth].
change ((shrincs_slh_decode_rows 35 16 (slice (concat wots ++ concat auth) 0 560),
  shrincs_slh_decode_rows 9 16 (slice (concat wots ++ concat auth) 560 144)) =
  (wots, auth)).
rewrite slice_cat_head.
have ht := slice_cat_tail (concat wots) (tval (concat auth)) 0 144.
change (slice (concat wots ++ concat auth) 560 144 = slice (concat auth) 0 144) in ht.
by rewrite ht slice_all !shrincs_slh_decode_concat.
Qed.

Lemma shrincs_slh_encode_decode_xmss :
  cancel shrincs_slh_decode_xmss shrincs_slh_encode_xmss.
Proof.
move=> signature.
apply: val_inj.
change (concat (shrincs_slh_decode_rows 35 16 (slice signature 0 560)) ++
  concat (shrincs_slh_decode_rows 9 16 (slice signature 560 144)) = tval signature).
by rewrite !shrincs_slh_concat_decode // -slice_cat slice_all.
Qed.

Definition shrincs_slh_byte_fors_component :=
  (Bytes 16 * 13.-tuple (Bytes 16))%type.

Definition shrincs_slh_encode_fors_component
    (component : shrincs_slh_byte_fors_component) : Bytes 224 :=
  [tuple of component.1 ++ concat component.2].

Definition shrincs_slh_decode_fors_component (encoded : Bytes 224) :
    shrincs_slh_byte_fors_component :=
  (slice encoded 0 16, shrincs_slh_decode_rows 13 16 (slice encoded 16 208)).

Lemma shrincs_slh_decode_encode_fors_component :
  cancel shrincs_slh_encode_fors_component shrincs_slh_decode_fors_component.
Proof.
move=> [secret auth].
change ((slice (secret ++ concat auth) 0 16,
  shrincs_slh_decode_rows 13 16 (slice (secret ++ concat auth) 16 208)) =
  (secret, auth)).
rewrite slice_cat_head.
have ht := slice_cat_tail secret (tval (concat auth)) 0 208.
change (slice (secret ++ concat auth) 16 208 = slice (concat auth) 0 208) in ht.
by rewrite ht slice_all shrincs_slh_decode_concat.
Qed.

Lemma shrincs_slh_encode_decode_fors_component :
  cancel shrincs_slh_decode_fors_component shrincs_slh_encode_fors_component.
Proof.
move=> component.
apply: val_inj.
change (slice component 0 16 ++
  concat (shrincs_slh_decode_rows 13 16 (slice component 16 208)) = tval component).
by rewrite shrincs_slh_concat_decode // -slice_cat slice_all.
Qed.

Definition shrincs_slh_byte_fors_signature :=
  10.-tuple shrincs_slh_byte_fors_component.

Definition shrincs_slh_encode_fors (signature : shrincs_slh_byte_fors_signature) :
    Bytes FORS_SIGNATURE_SIZE :=
  concat [tuple of map shrincs_slh_encode_fors_component signature].

Definition shrincs_slh_decode_fors (signature : Bytes FORS_SIGNATURE_SIZE) :
    shrincs_slh_byte_fors_signature :=
  [tuple of map shrincs_slh_decode_fors_component
    (shrincs_slh_decode_rows 10 224 signature)].

Definition shrincs_slh_byte_hypertree_signature :=
  5.-tuple shrincs_slh_byte_xmss_signature.

Definition shrincs_slh_encode_hypertree
    (signature : shrincs_slh_byte_hypertree_signature) :
    Bytes HYPERTREE_SIGNATURE_SIZE :=
  concat [tuple of map shrincs_slh_encode_xmss signature].

Definition shrincs_slh_decode_hypertree (signature : Bytes HYPERTREE_SIGNATURE_SIZE) :
    shrincs_slh_byte_hypertree_signature :=
  [tuple of map shrincs_slh_decode_xmss
    (shrincs_slh_decode_rows 5 704 signature)].

Lemma shrincs_slh_decode_encode_fors :
  cancel shrincs_slh_encode_fors shrincs_slh_decode_fors.
Proof.
move=> signature.
rewrite /shrincs_slh_decode_fors /shrincs_slh_encode_fors shrincs_slh_decode_concat.
apply: val_inj.
change (map shrincs_slh_decode_fors_component
  (map shrincs_slh_encode_fors_component signature) = tval signature).
exact: (mapK shrincs_slh_decode_encode_fors_component).
Qed.

Lemma shrincs_slh_encode_decode_fors :
  cancel shrincs_slh_decode_fors shrincs_slh_encode_fors.
Proof.
move=> signature.
rewrite /shrincs_slh_decode_fors /shrincs_slh_encode_fors.
have he : [tuple of map shrincs_slh_encode_fors_component
  [tuple of map shrincs_slh_decode_fors_component
    (shrincs_slh_decode_rows 10 224 signature)]] =
  shrincs_slh_decode_rows 10 224 signature.
{ apply: val_inj.
  exact: (mapK shrincs_slh_encode_decode_fors_component). }
by rewrite he shrincs_slh_concat_decode.
Qed.

Lemma shrincs_slh_decode_encode_hypertree :
  cancel shrincs_slh_encode_hypertree shrincs_slh_decode_hypertree.
Proof.
move=> signature.
rewrite /shrincs_slh_decode_hypertree /shrincs_slh_encode_hypertree shrincs_slh_decode_concat.
apply: val_inj.
change (map shrincs_slh_decode_xmss
  (map shrincs_slh_encode_xmss signature) = tval signature).
exact: (mapK shrincs_slh_decode_encode_xmss).
Qed.

Lemma shrincs_slh_encode_decode_hypertree :
  cancel shrincs_slh_decode_hypertree shrincs_slh_encode_hypertree.
Proof.
move=> signature.
rewrite /shrincs_slh_decode_hypertree /shrincs_slh_encode_hypertree.
have he : [tuple of map shrincs_slh_encode_xmss
  [tuple of map shrincs_slh_decode_xmss
    (shrincs_slh_decode_rows 5 704 signature)]] =
  shrincs_slh_decode_rows 5 704 signature.
{ apply: val_inj.
  exact: (mapK shrincs_slh_encode_decode_xmss). }
by rewrite he shrincs_slh_concat_decode.
Qed.
