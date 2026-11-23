(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.nodes

    The literal XMSS and FORS evaluators are total when all descendant
    indices fit in a 32-bit word. Bounds stay in binary integers. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia.
From Shrincs Require Import spec.
From Shrincs.internal.ssprove Require Import shape fxmss.model.nodes.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Definition shrincs_slh_spec_node_range (height : nat) (index : Z) : Prop :=
  (height <= 32)%coq_nat /\ (0 <= index)%Z /\
  (index < 2 ^ (32 - Z.of_nat height))%Z.

Lemma shrincs_slh_spec_uint32_unsigned (n : nat) :
  (Z.of_nat n < 2 ^ 32)%Z -> wunsigned (uint U32 n) = Z.of_nat n.
Proof.
move=> hn.
rewrite /uint wunsigned_repr_small //.
change (0 <= Z.of_nat n < 2 ^ 32)%Z.
lia.
Qed.

Lemma shrincs_slh_spec_uint32_nat (n : nat) :
  (Z.of_nat n < 2 ^ 32)%Z -> Z.to_nat (wunsigned (uint U32 n)) = n.
Proof.
move=> hn.
by rewrite shrincs_slh_spec_uint32_unsigned // Znat.Nat2Z.id.
Qed.

Lemma shrincs_slh_spec_node_index_bound h i :
  shrincs_slh_spec_node_range h i -> (0 <= i < 2 ^ 32)%Z.
Proof.
move=> [hh [hi hib]].
split; first exact hi.
have hp : (2 ^ (32 - Z.of_nat h) <= 2 ^ 32)%Z.
{ apply Z.pow_le_mono_r; lia. }
lia.
Qed.

Lemma shrincs_slh_spec_node_children h i :
  shrincs_slh_spec_node_range h.+1 i ->
  shrincs_slh_spec_node_range h (2*i)%Z /\
  shrincs_slh_spec_node_range h (2*i+1)%Z.
Proof.
move=> [hh [hi hib]].
have he : (32 - Z.of_nat h = Z.succ (32 - Z.of_nat h.+1))%Z by lia.
have hp : (2 ^ (32 - Z.of_nat h) = 2 * 2 ^ (32 - Z.of_nat h.+1))%Z.
{ rewrite he Z.pow_succ_r; lia. }
rewrite /shrincs_slh_spec_node_range hp.
split; repeat split; lia.
Qed.

Lemma shrincs_slh_spec_xmss_node_at_step fuel sk pk layer tree h i :
  (Z.of_nat h < 2 ^ 32)%Z -> (0 <= i < 2 ^ 32)%Z ->
  xmss_node_at fuel.+1 sk (wrepr U32 i) (uint U32 h) pk layer tree =
  if h == 0 then Some (wots_tw_pubkey_gen sk pk layer tree (wrepr U32 i))
  else if Z.ltb (2*i+1) (2^32) then
    if xmss_node_at fuel sk (wrepr U32 (2*i)) (uint U32 (h-1)) pk layer tree is Some l then
      if xmss_node_at fuel sk (wrepr U32 (2*i+1)) (uint U32 (h-1)) pk layer tree is Some r then
        Some (H pk (XmssTree layer tree (uint U32 h) (wrepr U32 i)) [tuple of l ++ r])
      else None
    else None
  else None.
Proof.
move=> hh hi.
cbn [xmss_node_at].
by rewrite shrincs_slh_spec_uint32_nat // wunsigned_repr_small.
Qed.

Lemma shrincs_slh_spec_xmss_node_at_total sk pk layer tree h i :
  shrincs_slh_spec_node_range h i ->
  exists node,
    xmss_node_at h.+1 sk (wrepr U32 i) (uint U32 h) pk layer tree = Some node.
Proof.
elim: h i => [|h ih] i hs.
- exists (wots_tw_pubkey_gen sk pk layer tree (wrepr U32 i)).
  by cbn [xmss_node_at]; rewrite shrincs_slh_spec_uint32_nat.
- have [hl hr] := shrincs_slh_spec_node_children hs.
  have [l hel] := ih _ hl.
  have [r her] := ih _ hr.
  have hi := shrincs_slh_spec_node_index_bound hs.
  have hir := shrincs_slh_spec_node_index_bound hr.
  have hh : (Z.of_nat h.+1 < 2 ^ 32)%Z by have [hheight _] := hs; lia.
  have htest : Z.ltb (2*i+1) (2^32) = true by apply Z.ltb_lt; exact hir.2.
  rewrite shrincs_slh_spec_xmss_node_at_step // htest subSS subn0 hel her.
  eexists; reflexivity.
Qed.

Lemma shrincs_slh_spec_fors_node_at_step fuel sk pk layer tree keypair h i :
  (Z.of_nat h < 2 ^ 32)%Z -> (0 <= i < 2 ^ 32)%Z ->
  fors_node_at fuel.+1 sk (wrepr U32 i) (uint U32 h) pk layer tree keypair =
  if h == 0 then Some (F pk (ForsTree layer tree keypair (uint U32 0) (wrepr U32 i))
    (fors_sk_gen sk pk layer tree keypair (wrepr U32 i)))
  else if Z.ltb (2*i+1) (2^32) then
    if fors_node_at fuel sk (wrepr U32 (2*i)) (uint U32 (h-1)) pk layer tree keypair is Some l then
      if fors_node_at fuel sk (wrepr U32 (2*i+1)) (uint U32 (h-1)) pk layer tree keypair is Some r then
        Some (H pk (ForsTree layer tree keypair (uint U32 h) (wrepr U32 i)) [tuple of l ++ r])
      else None
    else None
  else None.
Proof.
move=> hh hi.
cbn [fors_node_at].
by rewrite shrincs_slh_spec_uint32_nat // wunsigned_repr_small.
Qed.

Lemma shrincs_slh_spec_fors_node_at_total sk pk layer tree keypair h i :
  shrincs_slh_spec_node_range h i ->
  exists node,
    fors_node_at h.+1 sk (wrepr U32 i) (uint U32 h) pk layer tree keypair = Some node.
Proof.
elim: h i => [|h ih] i hs.
- exists (F pk (ForsTree layer tree keypair (uint U32 0) (wrepr U32 i))
    (fors_sk_gen sk pk layer tree keypair (wrepr U32 i))).
  by cbn [fors_node_at]; rewrite shrincs_slh_spec_uint32_nat.
- have [hl hr] := shrincs_slh_spec_node_children hs.
  have [l hel] := ih _ hl.
  have [r her] := ih _ hr.
  have hi := shrincs_slh_spec_node_index_bound hs.
  have hir := shrincs_slh_spec_node_index_bound hr.
  have hh : (Z.of_nat h.+1 < 2 ^ 32)%Z by have [hheight _] := hs; lia.
  have htest : Z.ltb (2*i+1) (2^32) = true by apply Z.ltb_lt; exact hir.2.
  rewrite shrincs_slh_spec_fors_node_at_step // htest subSS subn0 hel her.
  eexists; reflexivity.
Qed.

Lemma shrincs_slh_spec_xmss_node_total sk pk layer tree h i :
  shrincs_slh_spec_node_range h i ->
  exists node,
    xmss_node sk (wrepr U32 i) (uint U32 h) pk layer tree = Some node.
Proof.
move=> hs.
have hh : (Z.of_nat h < 2 ^ 32)%Z by have [hheight _] := hs; lia.
rewrite /xmss_node shrincs_slh_spec_uint32_nat //.
exact: shrincs_slh_spec_xmss_node_at_total hs.
Qed.

Lemma shrincs_slh_spec_fors_node_total sk pk layer tree keypair h i :
  shrincs_slh_spec_node_range h i ->
  exists node,
    fors_node sk (wrepr U32 i) (uint U32 h) pk layer tree keypair = Some node.
Proof.
move=> hs.
have hh : (Z.of_nat h < 2 ^ 32)%Z by have [hheight _] := hs; lia.
rewrite /fors_node shrincs_slh_spec_uint32_nat //.
exact: shrincs_slh_spec_fors_node_at_total hs.
Qed.

Lemma shrincs_slh_spec_node_parent h i :
  shrincs_slh_spec_node_range h i -> (h < 32)%coq_nat ->
  shrincs_slh_spec_node_range h.+1 (i/2)%Z.
Proof.
move=> [hh [hi hib]] hlt.
have he : (32 - Z.of_nat h = Z.succ (32 - Z.of_nat h.+1))%Z by lia.
have hp : (2 ^ (32 - Z.of_nat h) = 2 * 2 ^ (32 - Z.of_nat h.+1))%Z.
{ rewrite he Z.pow_succ_r; lia. }
rewrite /shrincs_slh_spec_node_range.
repeat split; try lia.
- apply Z.div_pos; lia.
- apply Z.div_lt_upper_bound; lia.
Qed.

Lemma shrincs_slh_spec_node_ancestor h i :
  (0 <= i < 2^32)%Z -> (h <= 32)%coq_nat ->
  shrincs_slh_spec_node_range h (i / 2 ^ Z.of_nat h)%Z.
Proof.
move=> hi hh.
have hpos : (0 < 2 ^ Z.of_nat h)%Z by apply Z.pow_pos_nonneg; lia.
have he : (32 = Z.of_nat h + (32 - Z.of_nat h))%Z by lia.
have hp : (2^32 = 2 ^ Z.of_nat h * 2 ^ (32 - Z.of_nat h))%Z.
{ rewrite {1}he Z.pow_add_r; lia. }
rewrite /shrincs_slh_spec_node_range.
repeat split; try lia.
- apply Z.div_pos; lia.
- apply Z.div_lt_upper_bound; lia.
Qed.

Lemma shrincs_slh_spec_node_sibling h i :
  shrincs_slh_spec_node_range h i -> (h < 32)%coq_nat ->
  shrincs_slh_spec_node_range h (Z.lxor i 1).
Proof.
move=> hs hh.
have hp := shrincs_slh_spec_node_parent hs hh.
have [hl hr] := shrincs_slh_spec_node_children hp.
rewrite (shrincs_fxmss_spec_xor_one hs.2.1).
by case: Z.eqb.
Qed.

Lemma shrincs_slh_spec_xmss_node_internal sk pk layer tree h i :
  shrincs_slh_spec_node_range h.+1 i ->
  xmss_node sk (wrepr U32 i) (uint U32 h.+1) pk layer tree =
    if xmss_node sk (wrepr U32 (2*i)) (uint U32 h) pk layer tree is Some l then
      if xmss_node sk (wrepr U32 (2*i+1)) (uint U32 h) pk layer tree is Some r then
        Some (H pk (XmssTree layer tree (uint U32 h.+1) (wrepr U32 i)) [tuple of l ++ r])
      else None
    else None.
Proof.
move=> hs.
have [hl hr] := shrincs_slh_spec_node_children hs.
have hi := shrincs_slh_spec_node_index_bound hs.
have hir := shrincs_slh_spec_node_index_bound hr.
have hh : (Z.of_nat h < 2 ^ 32)%Z by have [hheight _] := hs; lia.
have hhs : (Z.of_nat h.+1 < 2 ^ 32)%Z by have [hheight _] := hs; lia.
have htest : Z.ltb (2*i+1) (2^32) = true by apply Z.ltb_lt; exact hir.2.
rewrite /xmss_node !shrincs_slh_spec_uint32_nat //
  shrincs_slh_spec_xmss_node_at_step // htest subSS subn0.
reflexivity.
Qed.

Lemma shrincs_slh_spec_xmss_parent_node sk pk layer tree h i node sibling :
  shrincs_slh_spec_node_range h i -> (h < 32)%coq_nat ->
  xmss_node sk (wrepr U32 i) (uint U32 h) pk layer tree = Some node ->
  xmss_node sk (wrepr U32 (Z.lxor i 1)) (uint U32 h) pk layer tree = Some sibling ->
  xmss_node sk (wrepr U32 (i/2)) (uint U32 h.+1) pk layer tree =
    Some (if Z.eqb (i mod 2) 1 then
      H pk (XmssTree layer tree (uint U32 h.+1) (wrepr U32 (i/2))) [tuple of sibling ++ node]
    else H pk (XmssTree layer tree (uint U32 h.+1) (wrepr U32 (i/2))) [tuple of node ++ sibling]).
Proof.
move=> hs hh hn hsn.
have hp := shrincs_slh_spec_node_parent hs hh.
rewrite (shrincs_slh_spec_xmss_node_internal sk pk layer tree hp).
rewrite (shrincs_fxmss_spec_xor_one hs.2.1) in hsn.
have hsum := Z.div_mod i 2 ltac:(lia).
have hmod := Z.mod_pos_bound i 2 ltac:(lia).
case ho: (Z.eqb (i mod 2) 1) in hsn *.
- move/Z.eqb_eq: ho => ho.
  have he : (2*(i/2)+1 = i)%Z by lia.
  by rewrite he hn hsn.
- move/Z.eqb_neq: ho => ho.
  have he : (2*(i/2) = i)%Z by lia.
  rewrite he in hsn.
  by rewrite he hn hsn.
Qed.

Lemma shrincs_slh_spec_fors_node_internal sk pk layer tree keypair h i :
  shrincs_slh_spec_node_range h.+1 i ->
  fors_node sk (wrepr U32 i) (uint U32 h.+1) pk layer tree keypair =
    if fors_node sk (wrepr U32 (2*i)) (uint U32 h) pk layer tree keypair is Some l then
      if fors_node sk (wrepr U32 (2*i+1)) (uint U32 h) pk layer tree keypair is Some r then
        Some (H pk (ForsTree layer tree keypair (uint U32 h.+1) (wrepr U32 i)) [tuple of l ++ r])
      else None
    else None.
Proof.
move=> hs.
have [hl hr] := shrincs_slh_spec_node_children hs.
have hi := shrincs_slh_spec_node_index_bound hs.
have hir := shrincs_slh_spec_node_index_bound hr.
have hh : (Z.of_nat h < 2 ^ 32)%Z by have [hheight _] := hs; lia.
have hhs : (Z.of_nat h.+1 < 2 ^ 32)%Z by have [hheight _] := hs; lia.
have htest : Z.ltb (2*i+1) (2^32) = true by apply Z.ltb_lt; exact hir.2.
rewrite /fors_node !shrincs_slh_spec_uint32_nat //
  shrincs_slh_spec_fors_node_at_step // htest subSS subn0.
reflexivity.
Qed.

Lemma shrincs_slh_spec_fors_parent_node sk pk layer tree keypair h i node sibling :
  shrincs_slh_spec_node_range h i -> (h < 32)%coq_nat ->
  fors_node sk (wrepr U32 i) (uint U32 h) pk layer tree keypair = Some node ->
  fors_node sk (wrepr U32 (Z.lxor i 1)) (uint U32 h) pk layer tree keypair = Some sibling ->
  fors_node sk (wrepr U32 (i/2)) (uint U32 h.+1) pk layer tree keypair =
    Some (if Z.eqb (i mod 2) 1 then
      H pk (ForsTree layer tree keypair (uint U32 h.+1) (wrepr U32 (i/2))) [tuple of sibling ++ node]
    else H pk (ForsTree layer tree keypair (uint U32 h.+1) (wrepr U32 (i/2))) [tuple of node ++ sibling]).
Proof.
move=> hs hh hn hsn.
have hp := shrincs_slh_spec_node_parent hs hh.
rewrite (shrincs_slh_spec_fors_node_internal sk pk layer tree keypair hp).
rewrite (shrincs_fxmss_spec_xor_one hs.2.1) in hsn.
have hsum := Z.div_mod i 2 ltac:(lia).
have hmod := Z.mod_pos_bound i 2 ltac:(lia).
case ho: (Z.eqb (i mod 2) 1) in hsn *.
- move/Z.eqb_eq: ho => ho.
  have he : (2*(i/2)+1 = i)%Z by lia.
  by rewrite he hn hsn.
- move/Z.eqb_neq: ho => ho.
  have he : (2*(i/2) = i)%Z by lia.
  rewrite he in hsn.
  by rewrite he hn hsn.
Qed.
