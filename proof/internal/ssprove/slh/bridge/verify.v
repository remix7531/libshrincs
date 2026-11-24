(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.verify

    Decoded signatures recover the same public roots in the typed model and
    literal verifier, including adversarial signatures and domain rejection. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia.
From Shrincs Require Import spec schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.slh Require Import params instance model.xmss
  model.fors model.hypertree model.signature bridge.digest bridge.model.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Definition shrincs_slh_spec_recover_layer (pp : Bytes 16)
    (component : nat -> Bytes SPHX_XMSS_SIGNATURE_SIZE)
    (state : Bytes 16 * UInt64 * UInt32) j :=
  let: (message, tree, leaf) := state in
  (xmss_pubkey_from_sig leaf (component j) message pp (uint U8 j) tree,
    wrepr U64 (wunsigned tree / 512), wrepr U32 (wunsigned tree mod 512)).

Lemma shrincs_slh_sha256_recover_layer_eq pp layer index message
    (component : nat -> shrincs_slh_byte_xmss_signature) :
  (0 <= Z.of_nat (index %/ 512) < 2^64)%Z ->
  shrincs_slh_spec_recover_layer pp
    (fun j => shrincs_slh_encode_xmss (component j))
    (message, uint U64 (index %/ 512), uint U32 (index %% 512)) layer =
  (shrincs_slh_xmss_recover shrincs_slh_sha256 pp
    (shrincs_slh_layer_coord layer index) message (component layer),
    uint U64 (index %/ 512 %/ 512), uint U32 (index %/ 512 %% 512)).
Proof.
move=> hi.
have hl := shrincs_slh_sha256_layer_leaf_range index.
have hr := @shrincs_slh_sha256_xmss_recover_eq pp
  (shrincs_slh_layer_coord layer index) message (component layer) hl.
rewrite /shrincs_slh_spec_recover_layer -hr.
have [ht hf] := shrincs_slh_sha256_tree_shift hi.
by rewrite ht hf.
Qed.

Lemma shrincs_slh_sha256_layers_recover_eq count pp layer index message
    (component : nat -> shrincs_slh_byte_xmss_signature) :
  (0 <= Z.of_nat (index %/ 512) < 2^64)%Z ->
  (foldl (shrincs_slh_spec_recover_layer pp
      (fun j => shrincs_slh_encode_xmss (component j)))
    (message, uint U64 (index %/ 512), uint U32 (index %% 512))
    (iota layer count)).1.1 =
  shrincs_slh_layers_recover shrincs_slh_sha256 pp layer index message
    [seq component j | j <- iota layer count].
Proof.
elim: count layer index message => [|count ih] layer index message hi.
- by [].
- (* Each recovered root supplies the next layer's message. *)
  cbn [iota foldl map shrincs_slh_layers_recover].
  rewrite (shrincs_slh_sha256_recover_layer_eq _ _ _ _ hi).
  exact: ih (shrincs_slh_sha256_layer_tree_range hi).
Qed.

Lemma shrincs_slh_sha256_hypertree_component_slice
    (signature : shrincs_slh_byte_hypertree_signature) default j :
  j < 5 ->
  slice (shrincs_slh_encode_hypertree signature) (j * 704) 704 =
  shrincs_slh_encode_xmss (nth default signature j).
Proof.
move=> hj.
rewrite /shrincs_slh_encode_hypertree slice_flatten_rows.
change (nth (zeros 704) [seq shrincs_slh_encode_xmss c | c <- signature] j =
  shrincs_slh_encode_xmss (nth default signature j)).
by rewrite (nth_map default) ?size_tuple.
Qed.

Lemma shrincs_slh_sha256_hypertree_verify_eq pp index message root
    (signature : shrincs_slh_byte_hypertree_signature) :
  (0 <= Z.of_nat (index %/ 512) < 2^64)%Z ->
  hypertree_verify message (shrincs_slh_encode_hypertree signature) pp
    (uint U64 (index %/ 512)) (uint U32 (index %% 512)) root =
  (shrincs_slh_hypertree_recover shrincs_slh_sha256 pp index message signature
    == root).
Proof.
move=> hi.
pose component := fun j => nth (tnth signature ord0) signature j.
have hs := @shrincs_slh_sha256_layers_recover_eq
  5 pp 0 index message component hi.
have hm : [seq component j | j <- iota 0 5] = tval signature.
{ by rewrite /component map_nth_iota0 ?size_tuple // take_oversize ?size_tuple. }
rewrite hm in hs.
have hf : foldl (shrincs_slh_spec_recover_layer pp
    (fun j => slice (shrincs_slh_encode_hypertree signature) (j * 704) 704))
    (message, uint U64 (index %/ 512), uint U32 (index %% 512)) (iota 0 5) =
  foldl (shrincs_slh_spec_recover_layer pp
    (fun j => shrincs_slh_encode_xmss (component j)))
    (message, uint U64 (index %/ 512), uint U32 (index %% 512)) (iota 0 5).
{ apply: (shrincs_slh_foldl_eq (p:=fun j => j < 5)).
  - (* Slicing the byte signature selects the encoded model component. *)
    move=> [[m t] l] j hj.
    by rewrite /shrincs_slh_spec_recover_layer
      (shrincs_slh_sha256_hypertree_component_slice
        signature (tnth signature ord0) hj).
  - apply/allP => j; rewrite mem_iota add0n => /andP [_ hj].
    exact hj. }
rewrite /hypertree_verify.
change ((let: (m, _, _) := foldl (shrincs_slh_spec_recover_layer pp
    (fun j => slice (shrincs_slh_encode_hypertree signature) (j * 704) 704))
    (message, uint U64 (index %/ 512), uint U32 (index %% 512)) (iota 0 5)
  in m == root) =
  (shrincs_slh_hypertree_recover shrincs_slh_sha256 pp index message signature
    == root)).
rewrite hf.
case he: (foldl _ _ _) => [[m t] l].
rewrite he in hs.
change (m = shrincs_slh_layers_recover shrincs_slh_sha256 pp 0 index
  message signature) in hs.
by rewrite hs.
Qed.

(** Public verification uses decoded FORS and hypertree components. *)
Definition slh_model_verify (pk : Bytes 16 * Bytes 16)
    (cm : seq UInt8 * seq UInt8) (signature : seq UInt8) : bool :=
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
      shrincs_slh_hypertree_recover shrincs_slh_sha256 pk.1
        (shrincs_slh_digest_index tree leaf) node hs == pk.2
    else false
  else false.

Lemma slh_model_verify_literal pk cm signature :
  slh_model_verify pk cm signature =
  slh_dsa_verify cm.2 signature cm.1 pk.1 pk.2.
Proof.
rewrite /slh_model_verify /slh_dsa_verify.
case: (size cm.1 <= 255); last by [].
set framed := int_to_bytes (uint U8 0) 1 ++
  int_to_bytes (uint U8 (size cm.1)) 1 ++ cm.1 ++ cm.2.
case: ((size signature == SPHX_SIGNATURE_SIZE) &&
    Z.leb (Z.of_nat (size framed)) (Z.sub (Z.pow 2 61) 49)); last by [].
set R := slice signature 0 16.
have hd := shrincs_slh_spec_digest_range R pk.1 pk.2 framed.
change (let: (_, t, l) := slh_dsa_digest_message R pk.1 pk.2 framed in
  (0 <= wunsigned t < 2^36)%Z /\ (0 <= wunsigned l < 2^9)%Z) in hd.
case he: (slh_dsa_digest_message R pk.1 pk.2 framed) => [[digest tree] leaf].
rewrite he in hd.
have [hct [hcl hi]] := shrincs_slh_digest_index_coordinates tree hd.2.
rewrite shrincs_slh_sha256_fors_recover_eq shrincs_slh_encode_decode_fors.
cbn beta iota zeta.
rewrite !shrincs_slh_uint_unsigned.
rewrite -(shrincs_slh_sha256_hypertree_verify_eq _ _ _ _ hi)
  shrincs_slh_encode_decode_hypertree hct hcl.
reflexivity.
Qed.
