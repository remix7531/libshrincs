(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.table

    The typed stateless model at the literal SHA functions. Natural address
    coordinates use the specification's word encodings at the boundary;
    persistent secret tables replace the keyed derivation for ideal games. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs Require Import spec schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  bridge.wots model.fors model.hypertree model.signature.

Import PackageNotation.
#[local] Open Scope package_scope.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Definition shrincs_slh_sha256_hash (pp : bytes 16) (a : shrincs_slh_address)
    (nodes : seq (bytes 16)) : bytes 16 :=
  let: (layer, tree, tag, keypair, x, y) := a in
  let layer := uint U8 layer in
  let tree := uint U64 tree in
  let keypair := uint U32 keypair in
  let first := nth (zeros 16) nodes 0 in
  let second := nth (zeros 16) nodes 1 in
  match tag with
  | 0 => F pp (WotsTwHash layer tree keypair (uint U32 x) (uint U32 y)) first
  | 1 => T_sl pp (WotsTwPk layer tree keypair)
      (slice (flatten [seq tval node | node <- nodes]) 0 WOTS_TW_CHAINS_SIZE)
  | 2 => H pp (XmssTree layer tree (uint U32 x) (uint U32 y)) [tuple of first ++ second]
  | 3 => if x == 0 then
      F pp (ForsTree layer tree keypair (uint U32 x) (uint U32 y)) first
    else H pp (ForsTree layer tree keypair (uint U32 x) (uint U32 y))
      [tuple of first ++ second]
  | 4 => T_k pp (ForsRoots layer tree keypair)
      (slice (flatten [seq tval node | node <- nodes]) 0 (SPHX_FORS_COUNT * 16))
  | _ => zeros 16
  end.

Definition shrincs_slh_sha256_prf (pp sk : bytes 16) (a : shrincs_slh_address) : bytes 16 :=
  let: (layer, tree, tag, keypair, x, y) := a in
  match tag with
  | 5 => PRF pp sk (WotsTwPrf (uint U8 layer) (uint U64 tree) (uint U32 keypair) (uint U32 x))
  | 6 => PRF pp sk (ForsPrf (uint U8 layer) (uint U64 tree) (uint U32 keypair) (uint U32 y))
  | _ => zeros 16
  end.

Definition shrincs_slh_sha256_digits (message : bytes 16) :
    slh_chain_count.-tuple 'I_slh_chain_base :=
  [tuple Ordinal (shrincs_slh_spec_digit_bound message i) | i < slh_chain_count].

Definition shrincs_slh_sha256 : slh_params := {|
  slh_PP := bytes 16;
  slh_N := bytes 16;
  slh_Key := bytes 16;
  slh_hash := shrincs_slh_sha256_hash;
  slh_prf := shrincs_slh_sha256_prf;
  slh_encode := shrincs_slh_sha256_digits
|}.

Definition shrincs_slh_secret_address : choice_type :=
  (((('nat × 'nat) × 'nat) × 'nat) × 'nat) × 'nat.
Definition shrincs_slh_secret_table : choice_type :=
  chMap shrincs_slh_secret_address (bytes 16).

Definition shrincs_slh_table : slh_params := {|
  slh_PP := bytes 16;
  slh_N := bytes 16;
  slh_Key := shrincs_slh_secret_table;
  slh_hash := shrincs_slh_sha256_hash;
  slh_prf := fun _ keys a => odflt (zeros 16) (getm keys a);
  slh_encode := shrincs_slh_sha256_digits
|}.

Lemma shrincs_slh_sha256_digit_eq message (i : 'I_slh_chain_count) :
  nat_of_ord (tnth (slh_encode shrincs_slh_sha256 message) i) =
    nth 0 (wots_tw_message_to_indexes message) i.
Proof. by rewrite /shrincs_slh_sha256 /shrincs_slh_sha256_digits tnth_mktuple. Qed.

Lemma shrincs_slh_sha256_chain_eq pp a i x s n :
  s + n <= slh_chain_base ->
  shrincs_slh_chain shrincs_slh_sha256 pp a i x s n =
    wots_tw_chain_iter x s (s+n) pp (uint U8 a.1.1) (uint U64 a.1.2)
      (uint U32 a.2) (uint U32 i).
Proof.
elim: n x s => [|n ih] x s hs.
- by rewrite /shrincs_slh_chain /wots_tw_chain_iter /range addn0 subnn.
- have hsw : s < slh_chain_base.
  { by apply: (leq_trans _ hs); rewrite addnS ltnS leq_addr. }
  rewrite /shrincs_slh_chain chainc_shift FcE //.
  change (shrincs_slh_chain shrincs_slh_sha256 pp a i
    (F pp (WotsTwHash (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)
      (uint U32 i) (uint U32 s)) x) s.+1 n =
    wots_tw_chain_iter x s (s+n.+1) pp (uint U8 a.1.1) (uint U64 a.1.2)
      (uint U32 a.2) (uint U32 i)).
  have hs' : s.+1 + n <= slh_chain_base by rewrite addSnnS.
  rewrite (ih _ _ hs') /wots_tw_chain_iter /range.
  have -> : s.+1 + n - s.+1 = n by rewrite addKn.
  have -> : s + n.+1 - s = n.+1 by rewrite addKn.
  by [].
Qed.

Lemma shrincs_slh_sha256_wots_sign_eq pp sk a message :
  concat (shrincs_slh_wots_sign shrincs_slh_sha256 pp a message
    (shrincs_slh_wots_secrets shrincs_slh_sha256 pp sk a)) =
  wots_tw_sign message sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2).
Proof.
rewrite /wots_tw_sign.
apply: congr1.
apply: eq_from_tnth => i.
rewrite /shrincs_slh_wots_sign tnth_mktuple /shrincs_slh_wots_secrets tnth_mktuple.
rewrite (tnth_nth (zeros 16)).
change (shrincs_slh_chain shrincs_slh_sha256 pp a i
  (slh_prf shrincs_slh_sha256 pp sk (shrincs_slh_wots_prf_address a i)) 0
  (tnth (slh_encode shrincs_slh_sha256 message) i) =
  nth (zeros 16) [seq wots_tw_chain_iter
    (PRF pp sk (WotsTwPrf (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) (uint U32 j)))
    0 (nth 0 (wots_tw_message_to_indexes message) j) pp
    (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) (uint U32 j) | j <- iota 0 35] i).
rewrite (nth_map 0) ?size_iota ?ltn_ord // nth_iota ?ltn_ord // add0n.
have hd : 0 + tnth (slh_encode shrincs_slh_sha256 message) i <= slh_chain_base.
{ rewrite add0n. exact: ltnW (ltn_ord _). }
rewrite shrincs_slh_sha256_chain_eq // add0n shrincs_slh_sha256_digit_eq.
reflexivity.
Qed.

Lemma shrincs_slh_tnth_map_iota (T : Type) n (f : nat -> T) (default : T) (i : 'I_n) :
  tnth [tuple of [seq f j | j <- iota 0 n]] i = f i.
Proof.
rewrite (tnth_nth default).
change (nth default [seq f j | j <- iota 0 n] i = f i).
by rewrite (nth_map 0) ?size_iota ?ltn_ord // nth_iota ?ltn_ord // add0n.
Qed.

Lemma shrincs_slh_sha256_wots_compress_eq pp a (nodes : 35.-tuple (bytes 16)) :
  slh_hash shrincs_slh_sha256 pp (shrincs_slh_wots_pk_address a) nodes =
  T_sl pp (WotsTwPk (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)) (concat nodes).
Proof.
change (T_sl pp (WotsTwPk (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2))
  (slice (concat nodes) 0 560) =
  T_sl pp (WotsTwPk (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)) (concat nodes)).
by rewrite slice_all.
Qed.

Lemma shrincs_slh_sha256_wots_recover_eq pp a message signature :
  shrincs_slh_wots_recover shrincs_slh_sha256 pp a message signature =
  wots_tw_pubkey_from_sig (concat signature) message pp
    (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2).
Proof.
rewrite /shrincs_slh_wots_recover shrincs_slh_sha256_wots_compress_eq
  /wots_tw_pubkey_from_sig.
apply: congr1.
apply: congr1.
apply: eq_from_tnth => i.
rewrite tnth_mktuple (shrincs_slh_tnth_map_iota _ (zeros 16)).
rewrite slice_flatten_rows -(tnth_nth (zeros 16)).
have hd : tnth (slh_encode shrincs_slh_sha256 message) i <= slh_chain_base.-1.
{ exact: (ltn_ord (tnth (slh_encode shrincs_slh_sha256 message) i)). }
have hb : tnth (slh_encode shrincs_slh_sha256 message) i +
    (slh_chain_base.-1 - tnth (slh_encode shrincs_slh_sha256 message) i) <= slh_chain_base.
{ by rewrite subnKC // leq_pred. }
rewrite shrincs_slh_sha256_chain_eq // subnKC // shrincs_slh_sha256_digit_eq.
reflexivity.
Qed.

Lemma shrincs_slh_sha256_wots_public_eq pp sk a :
  shrincs_slh_wots_public shrincs_slh_sha256 pp a
    (shrincs_slh_wots_secrets shrincs_slh_sha256 pp sk a) =
  wots_tw_pubkey_gen sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2).
Proof.
have hc := shrincs_slh_wots_correct shrincs_slh_sha256 pp a (zeros 16)
  (shrincs_slh_wots_secrets shrincs_slh_sha256 pp sk a).
rewrite shrincs_slh_sha256_wots_recover_eq shrincs_slh_sha256_wots_sign_eq
  shrincs_slh_spec_wots_correct in hc.
exact: esym hc.
Qed.
