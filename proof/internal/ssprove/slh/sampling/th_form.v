(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.sampling.th_form

    Every typed hash call of the stateless model is [Th] at the tweak and
    message of its address. The reductions query the public games at exactly
    these pairs. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape hash.
From Shrincs.internal.ssprove.slh Require Import params instance.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

#[local] Open Scope nat_scope.

Definition slh_th_tweak (a : shrincs_slh_address) : tweak :=
  let: (layer, tree, tag, keypair, x, y) := a in
  match tag with
  | 0 => tweak_of (WotsTwHash (uint U8 layer) (uint U64 tree) (uint U32 keypair)
      (uint U32 x) (uint U32 y))
  | 1 => tweak_of (WotsTwPk (uint U8 layer) (uint U64 tree) (uint U32 keypair))
  | 2 => tweak_of (XmssTree (uint U8 layer) (uint U64 tree) (uint U32 x)
      (uint U32 y))
  | 3 => tweak_of (ForsTree (uint U8 layer) (uint U64 tree) (uint U32 keypair)
      (uint U32 x) (uint U32 y))
  | 4 => tweak_of (ForsRoots (uint U8 layer) (uint U64 tree) (uint U32 keypair))
  | _ => tweak_of (WotsTwPrf (uint U8 layer) (uint U64 tree) (uint U32 keypair)
      (uint U32 x))
  end.

Definition slh_th_message (a : shrincs_slh_address) (nodes : seq (bytes 16)) :
    seq UInt8 :=
  let: (layer, tree, tag, keypair, x, y) := a in
  let first := nth (zeros 16) nodes 0 in
  let second := nth (zeros 16) nodes 1 in
  match tag with
  | 0 => tval first
  | 1 => slice (flatten [seq tval node | node <- nodes]) 0 WOTS_TW_CHAINS_SIZE
  | 2 => tval first ++ tval second
  | 3 => if x == 0 then tval first else tval first ++ tval second
  | 4 => slice (flatten [seq tval node | node <- nodes]) 0 (SPHX_FORS_COUNT * 16)
  | _ => [::]
  end.

(** Addresses of the hash tags (types 0 to 4). *)
Definition slh_hash_tag (a : shrincs_slh_address) : bool := a.1.1.1.2 <= 4.

Lemma shrincs_slh_sha256_hash_Th pp a nodes :
  slh_hash_tag a ->
  shrincs_slh_sha256_hash pp a nodes =
  Th pp (slh_th_tweak a) (slh_th_message a nodes).
Proof.
case: a => [[[[[layer tree] tag] keypair] x] y].
rewrite /slh_hash_tag /= => h.
case: tag h => [|[|[|[|[|tag]]]]] h.
all: try reflexivity.
- by case: (x == 0).
- exfalso; move: h; apply/negP; rewrite -ltnNge; exact: (leq_addr tag 5).
Qed.
