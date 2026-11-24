(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.model

    The typed SHA model agrees with the literal tree evaluators, FORS
    compression. Digest bounds justify the natural-to-word coordinates
    used by the hypertree and full-verification bridges. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia.
From Shrincs Require Import spec schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.slh Require Import params instance model.address model.wots
  model.merkle model.xmss model.fors model.hypertree model.signature bridge.nodes bridge.xmss bridge.fors bridge.digest.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma shrincs_slh_sha256_xmss_node_at_eq pp sk a h i :
  shrincs_slh_spec_node_range h (Z.of_nat i) ->
  xmss_node_at h.+1 sk (uint U32 i) (uint U32 h) pp
    (uint U8 a.1.1) (uint U64 a.1.2) =
  Some (shrincs_slh_xmss_node shrincs_slh_sha256 pp sk a h i).
Proof.
elim: h i => [|h ih] i hs.
- have hi := shrincs_slh_spec_node_index_bound hs.
  change (xmss_node_at 1 sk (wrepr U32 (Z.of_nat i)) (uint U32 0) pp
    (uint U8 a.1.1) (uint U64 a.1.2) =
    Some (shrincs_slh_xmss_leaf shrincs_slh_sha256 pp sk a i)).
  rewrite shrincs_slh_spec_xmss_node_at_step //.
  change (Some (wots_tw_pubkey_gen sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 i)) =
    Some (shrincs_slh_xmss_leaf shrincs_slh_sha256 pp sk a i)).
  by rewrite /shrincs_slh_xmss_leaf shrincs_slh_sha256_wots_public_eq.
- have [hl hr] := shrincs_slh_spec_node_children hs.
  have hil : Z.of_nat i.*2 = (2 * Z.of_nat i)%Z.
  { rewrite -addnn addnE Znat.Nat2Z.inj_add; lia. }
  have hir : Z.of_nat i.*2.+1 = (2 * Z.of_nat i + 1)%Z.
  { rewrite Znat.Nat2Z.inj_succ hil; lia. }
  rewrite -hil in hl.
  rewrite -hir in hr.
  have hi := shrincs_slh_spec_node_index_bound hs.
  have hri := shrincs_slh_spec_node_index_bound hr.
  have hh : (Z.of_nat h.+1 < 2^32)%Z by have [hh _] := hs; lia.
  have htest : Z.ltb (2 * Z.of_nat i + 1) (2^32) = true.
  { apply Z.ltb_lt. rewrite -hir. exact hri.2. }
  change (xmss_node_at h.+2 sk (wrepr U32 (Z.of_nat i)) (uint U32 h.+1) pp
    (uint U8 a.1.1) (uint U64 a.1.2) =
    Some (shrincs_slh_xmss_node shrincs_slh_sha256 pp sk a h.+1 i)).
  rewrite shrincs_slh_spec_xmss_node_at_step // htest subSS subn0 -hir -hil.
  rewrite (ih _ hl) (ih _ hr).
  reflexivity.
Qed.

Lemma shrincs_slh_sha256_fors_node_at_eq pp sk a h i :
  shrincs_slh_spec_node_range h (Z.of_nat i) ->
  fors_node_at h.+1 sk (uint U32 i) (uint U32 h) pp
    (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) =
  Some (shrincs_slh_fors_node shrincs_slh_sha256 pp sk a h i).
Proof.
elim: h i => [|h ih] i hs.
- have hi := shrincs_slh_spec_node_index_bound hs.
  change (fors_node_at 1 sk (wrepr U32 (Z.of_nat i)) (uint U32 0) pp
    (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) =
    Some (shrincs_slh_fors_leaf shrincs_slh_sha256 pp sk a i)).
  by rewrite shrincs_slh_spec_fors_node_at_step.
- have [hl hr] := shrincs_slh_spec_node_children hs.
  have hil : Z.of_nat i.*2 = (2 * Z.of_nat i)%Z.
  { rewrite -addnn addnE Znat.Nat2Z.inj_add; lia. }
  have hir : Z.of_nat i.*2.+1 = (2 * Z.of_nat i + 1)%Z.
  { rewrite Znat.Nat2Z.inj_succ hil; lia. }
  rewrite -hil in hl.
  rewrite -hir in hr.
  have hi := shrincs_slh_spec_node_index_bound hs.
  have hri := shrincs_slh_spec_node_index_bound hr.
  have hh : (Z.of_nat h.+1 < 2^32)%Z by have [hh _] := hs; lia.
  have htest : Z.ltb (2 * Z.of_nat i + 1) (2^32) = true.
  { apply Z.ltb_lt. rewrite -hir. exact hri.2. }
  change (fors_node_at h.+2 sk (wrepr U32 (Z.of_nat i)) (uint U32 h.+1) pp
    (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) =
    Some (shrincs_slh_fors_node shrincs_slh_sha256 pp sk a h.+1 i)).
  rewrite shrincs_slh_spec_fors_node_at_step // htest subSS subn0 -hir -hil.
  rewrite (ih _ hl) (ih _ hr).
  reflexivity.
Qed.

Lemma shrincs_slh_sha256_xmss_node_eq pp sk a h i :
  shrincs_slh_spec_node_range h (Z.of_nat i) ->
  xmss_node sk (uint U32 i) (uint U32 h) pp
    (uint U8 a.1.1) (uint U64 a.1.2) =
  Some (shrincs_slh_xmss_node shrincs_slh_sha256 pp sk a h i).
Proof.
move=> hs.
have hh : (Z.of_nat h < 2^32)%Z by have [hh _] := hs; lia.
rewrite /xmss_node shrincs_slh_spec_uint32_nat //.
exact: shrincs_slh_sha256_xmss_node_at_eq hs.
Qed.

Lemma shrincs_slh_sha256_fors_node_eq pp sk a h i :
  shrincs_slh_spec_node_range h (Z.of_nat i) ->
  fors_node sk (uint U32 i) (uint U32 h) pp
    (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) =
  Some (shrincs_slh_fors_node shrincs_slh_sha256 pp sk a h i).
Proof.
move=> hs.
have hh : (Z.of_nat h < 2^32)%Z by have [hh _] := hs; lia.
rewrite /fors_node shrincs_slh_spec_uint32_nat //.
exact: shrincs_slh_sha256_fors_node_at_eq hs.
Qed.

Lemma shrincs_slh_ancestor_Z i j :
  Z.of_nat (i %/ expn 2 j) = (Z.of_nat i / 2 ^ Z.of_nat j)%Z.
Proof. by rewrite divnZE ?expn_eq0 // Z_of_nat_expn2. Qed.

Lemma shrincs_slh_odd_Z i :
  Z.eqb (Z.of_nat i mod 2) 1 = odd i.
Proof.
rewrite -(modnZE i (b:=2) isT) modn2.
by case: odd.
Qed.

Lemma shrincs_slh_sibling_Z i :
  Z.of_nat (shrincs_slh_sibling i) = Z.lxor (Z.of_nat i) 1.
Proof.
rewrite /shrincs_slh_sibling
  (fxmss.model.nodes.shrincs_fxmss_spec_xor_one (Znat.Nat2Z.is_nonneg i))
  shrincs_slh_odd_Z -(divnZE i (b:=2) isT) divn2.
have h := odd_double_half i.
case ho: (odd i) in h *.
- rewrite -{1}h add1n.
  change (Z.of_nat i./2.*2 = (2 * Z.of_nat i./2)%Z).
  rewrite -addnn addnE Znat.Nat2Z.inj_add; lia.
- rewrite -{1}h add0n.
  change (Z.of_nat i./2.*2.+1 = (2 * Z.of_nat i./2 + 1)%Z).
  rewrite Znat.Nat2Z.inj_succ -addnn addnE Znat.Nat2Z.inj_add; lia.
Qed.

Lemma shrincs_slh_sha256_xmss_honest_node_eq pp sk a h i :
  shrincs_slh_spec_node_range h (Z.of_nat i) ->
  shrincs_slh_xmss_node shrincs_slh_sha256 pp sk a h i =
  shrincs_slh_spec_xmss_honest_node sk pp (uint U8 a.1.1) (uint U64 a.1.2) h (Z.of_nat i).
Proof.
move=> hs.
rewrite /shrincs_slh_spec_xmss_honest_node.
by rewrite (shrincs_slh_sha256_xmss_node_eq pp sk a hs).
Qed.

Lemma shrincs_slh_sha256_fors_honest_node_eq pp sk a h i :
  shrincs_slh_spec_node_range h (Z.of_nat i) ->
  shrincs_slh_fors_node shrincs_slh_sha256 pp sk a h i =
  shrincs_slh_spec_fors_honest_node sk pp (uint U8 a.1.1) (uint U64 a.1.2)
    (uint U32 a.2) h (Z.of_nat i).
Proof.
move=> hs.
rewrite /shrincs_slh_spec_fors_honest_node.
by rewrite (shrincs_slh_sha256_fors_node_eq pp sk a hs).
Qed.

Lemma shrincs_slh_sha256_xmss_auth_nth pp sk a j :
  (0 <= Z.of_nat a.2 < 2^32)%Z -> j < 9 ->
  nth (zeros 16) (shrincs_slh_xmss_auth shrincs_slh_sha256 pp sk a) j =
  shrincs_slh_spec_xmss_sibling sk pp (uint U8 a.1.1) (uint U64 a.1.2) (Z.of_nat a.2) j.
Proof.
move=> hi hj.
have hj32 : (j < 32)%coq_nat by move/ltP: hj; lia.
have hc := shrincs_slh_spec_node_ancestor hi (Nat.lt_le_incl _ _ hj32).
have hs := shrincs_slh_spec_node_sibling hc hj32.
rewrite -shrincs_slh_ancestor_Z -shrincs_slh_sibling_Z in hs.
change (nth (zeros 16) (shrincs_slh_auth
  (shrincs_slh_xmss_leaf shrincs_slh_sha256 pp sk a)
  (shrincs_slh_xmss_hash shrincs_slh_sha256 pp a) 9 a.2) j =
  shrincs_slh_spec_xmss_sibling sk pp (uint U8 a.1.1) (uint U64 a.1.2) (Z.of_nat a.2) j).
rewrite shrincs_slh_auth_nth //.
change (shrincs_slh_xmss_node shrincs_slh_sha256 pp sk a j
  (shrincs_slh_sibling (a.2 %/ expn 2 j)) =
  shrincs_slh_spec_xmss_sibling sk pp (uint U8 a.1.1) (uint U64 a.1.2) (Z.of_nat a.2) j).
rewrite (shrincs_slh_sha256_xmss_honest_node_eq pp sk a hs).
by rewrite /shrincs_slh_spec_xmss_sibling shrincs_slh_sibling_Z shrincs_slh_ancestor_Z.
Qed.

Lemma shrincs_slh_sha256_xmss_auth_eq pp sk a :
  (0 <= Z.of_nat a.2 < 2^32)%Z ->
  shrincs_slh_xmss_auth shrincs_slh_sha256 pp sk a =
  [tuple of [seq shrincs_slh_spec_xmss_sibling sk pp (uint U8 a.1.1) (uint U64 a.1.2)
    (Z.of_nat a.2) j | j <- iota 0 9]].
Proof.
move=> hi.
apply: eq_from_tnth => j.
rewrite (shrincs_slh_tnth_map_iota _ (zeros 16)) (tnth_nth (zeros 16)).
exact: shrincs_slh_sha256_xmss_auth_nth hi (ltn_ord j).
Qed.

Lemma shrincs_slh_sha256_xmss_sign_eq pp sk a message :
  (0 <= Z.of_nat a.2 < 2^32)%Z ->
  xmss_sign message sk (uint U32 a.2) pp (uint U8 a.1.1) (uint U64 a.1.2) =
  Some (shrincs_slh_encode_xmss (shrincs_slh_xmss_sign shrincs_slh_sha256 pp sk a message)).
Proof.
move=> hi.
rewrite /shrincs_slh_encode_xmss /shrincs_slh_xmss_sign.
change (xmss_sign message sk (uint U32 a.2) pp (uint U8 a.1.1) (uint U64 a.1.2) =
  Some [tuple of concat (shrincs_slh_wots_sign shrincs_slh_sha256 pp a message
    (shrincs_slh_wots_secrets shrincs_slh_sha256 pp sk a)) ++
    concat (shrincs_slh_xmss_auth shrincs_slh_sha256 pp sk a)]).
rewrite shrincs_slh_sha256_wots_sign_eq (shrincs_slh_sha256_xmss_auth_eq pp sk hi).
rewrite (shrincs_slh_spec_xmss_sign_eq message sk pp (uint U8 a.1.1) (uint U64 a.1.2) hi).
set auth := concat [tuple of [seq shrincs_slh_spec_xmss_sibling sk pp
  (uint U8 a.1.1) (uint U64 a.1.2) (Z.of_nat a.2) j | j <- iota 0 9]].
set ws := wots_tw_sign message sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2).
change (Some (slice [tuple of ws ++ auth] 0 704) = Some [tuple of ws ++ auth]).
by rewrite slice_all.
Qed.

Lemma shrincs_slh_sha256_xmss_merkle_eq pp a (auth : 9.-tuple (Bytes 16)) node :
  shrincs_slh_merkle_recover (shrincs_slh_xmss_hash shrincs_slh_sha256 pp a) 9 a.2 auth node =
  foldl (shrincs_slh_spec_xmss_recover_step pp (uint U8 a.1.1) (uint U64 a.1.2)
    (Z.of_nat a.2) (concat auth)) node (iota 0 9).
Proof.
rewrite /shrincs_slh_merkle_recover.
have he current j : j < 9 ->
  shrincs_slh_merkle_step (shrincs_slh_xmss_hash shrincs_slh_sha256 pp a)
    a.2 auth node current j =
  shrincs_slh_spec_xmss_recover_step pp (uint U8 a.1.1) (uint U64 a.1.2)
    (Z.of_nat a.2) (concat auth) current j.
{ move=> hj.
  rewrite /shrincs_slh_merkle_step /shrincs_slh_spec_xmss_recover_step
    /fxmss.model.auth.shrincs_fxmss_spec_ancestor slice_flatten_rows addn1
    -!shrincs_slh_ancestor_Z shrincs_slh_odd_Z.
  have hn : nth node auth j = nth (zeros 16) auth j.
  { apply: set_nth_default. by rewrite size_tuple. }
  rewrite hn.
  by case: odd. }
have hfold js : all (fun j => j < 9) js -> forall current,
  foldl (shrincs_slh_merkle_step (shrincs_slh_xmss_hash shrincs_slh_sha256 pp a)
    a.2 auth node) current js =
  foldl (shrincs_slh_spec_xmss_recover_step pp (uint U8 a.1.1) (uint U64 a.1.2)
    (Z.of_nat a.2) (concat auth)) current js.
{ elim: js => [|j js ih]; first by [].
  move/andP=> [hj hjs] current.
  cbn [foldl].
  rewrite (he current j hj).
  exact (ih hjs (shrincs_slh_spec_xmss_recover_step pp (uint U8 a.1.1)
    (uint U64 a.1.2) (Z.of_nat a.2) (concat auth) current j)). }
apply: hfold.
apply/allP=> j; rewrite mem_iota add0n; by move/andP=> [_ hj].
Qed.

Lemma shrincs_slh_sha256_xmss_recover_eq pp a message signature :
  (0 <= Z.of_nat a.2 < 2^32)%Z ->
  shrincs_slh_xmss_recover shrincs_slh_sha256 pp a message signature =
  xmss_pubkey_from_sig (uint U32 a.2) (shrincs_slh_encode_xmss signature)
    message pp (uint U8 a.1.1) (uint U64 a.1.2).
Proof.
move=> hi.
case: signature => [ws auth].
rewrite /shrincs_slh_xmss_recover shrincs_slh_sha256_wots_recover_eq
  shrincs_slh_sha256_xmss_merkle_eq /xmss_pubkey_from_sig /shrincs_slh_encode_xmss.
change (foldl (shrincs_slh_spec_xmss_recover_step pp (uint U8 a.1.1) (uint U64 a.1.2)
  (Z.of_nat a.2) (concat auth))
  (wots_tw_pubkey_from_sig (concat ws) message pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2))
  (iota 0 9) =
  foldl (shrincs_slh_spec_xmss_recover_step pp (uint U8 a.1.1) (uint U64 a.1.2)
    (wunsigned (uint U32 a.2)) (slice (concat ws ++ concat auth) 560 144))
  (wots_tw_pubkey_from_sig (slice (concat ws ++ concat auth) 0 560) message pp
    (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)) (iota 0 9)).
rewrite slice_cat_head.
have ht := slice_cat_tail (concat ws) (tval (concat auth)) 0 144.
change (slice (concat ws ++ concat auth) 560 144 = slice (concat auth) 0 144) in ht.
by rewrite ht slice_all (wunsigned_repr_small (ws:=U32) hi).
Qed.

Lemma shrincs_slh_sha256_fors_auth_nth pp sk a i j :
  (0 <= Z.of_nat i < 2^32)%Z -> j < 13 ->
  nth (zeros 16) (shrincs_slh_fors_auth shrincs_slh_sha256 pp sk a i) j =
  shrincs_slh_spec_fors_sibling sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) (Z.of_nat i) j.
Proof.
move=> hi hj.
have hj32 : (j < 32)%coq_nat by move/ltP: hj; lia.
have hc := shrincs_slh_spec_node_ancestor hi (Nat.lt_le_incl _ _ hj32).
have hs := shrincs_slh_spec_node_sibling hc hj32.
rewrite -shrincs_slh_ancestor_Z -shrincs_slh_sibling_Z in hs.
change (nth (zeros 16) (shrincs_slh_auth
  (shrincs_slh_fors_leaf shrincs_slh_sha256 pp sk a)
  (shrincs_slh_fors_hash shrincs_slh_sha256 pp a) 13 i) j =
  shrincs_slh_spec_fors_sibling sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) (Z.of_nat i) j).
rewrite shrincs_slh_auth_nth //.
change (shrincs_slh_fors_node shrincs_slh_sha256 pp sk a j
  (shrincs_slh_sibling (i %/ expn 2 j)) =
  shrincs_slh_spec_fors_sibling sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) (Z.of_nat i) j).
rewrite (shrincs_slh_sha256_fors_honest_node_eq pp sk a hs).
by rewrite /shrincs_slh_spec_fors_sibling shrincs_slh_sibling_Z shrincs_slh_ancestor_Z.
Qed.

Lemma shrincs_slh_sha256_fors_auth_eq pp sk a i :
  (0 <= Z.of_nat i < 2^32)%Z ->
  shrincs_slh_fors_auth shrincs_slh_sha256 pp sk a i =
  [tuple of [seq shrincs_slh_spec_fors_sibling sk pp (uint U8 a.1.1) (uint U64 a.1.2)
    (uint U32 a.2) (Z.of_nat i) j | j <- iota 0 13]].
Proof.
move=> hi.
apply: eq_from_tnth => j.
rewrite (shrincs_slh_tnth_map_iota _ (zeros 16)) (tnth_nth (zeros 16)).
exact: shrincs_slh_sha256_fors_auth_nth hi (ltn_ord j).
Qed.


Definition shrincs_slh_sha256_fors_indices (message : Bytes FORS_DIGEST_SIZE) :
    shrincs_slh_fors_indices :=
  [tuple Ordinal (shrincs_slh_spec_base_digit_bound message 13 10 i) | i < 10].

Lemma shrincs_slh_sha256_fors_index_eq message (j : 'I_10) :
  shrincs_slh_fors_index (shrincs_slh_sha256_fors_indices message) j =
  shrincs_slh_spec_fors_index message j.
Proof.
by rewrite /shrincs_slh_fors_index /shrincs_slh_sha256_fors_indices tnth_mktuple.
Qed.

Lemma shrincs_slh_sha256_fors_component_eq pp sk a i :
  (0 <= Z.of_nat i < 2^32)%Z ->
  tval (shrincs_slh_encode_fors_component
    (shrincs_slh_fors_secret shrincs_slh_sha256 pp sk a i,
     shrincs_slh_fors_auth shrincs_slh_sha256 pp sk a i)) =
  shrincs_slh_spec_fors_component sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) i.
Proof.
move=> hi.
rewrite /shrincs_slh_encode_fors_component.
change (shrincs_slh_fors_secret shrincs_slh_sha256 pp sk a i ++
  concat (shrincs_slh_fors_auth shrincs_slh_sha256 pp sk a i) =
  shrincs_slh_spec_fors_component sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) i).
rewrite (shrincs_slh_sha256_fors_auth_eq pp sk a hi).
reflexivity.
Qed.

Lemma shrincs_slh_sha256_fors_sign_eq pp sk a message :
  fors_sign message sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) =
  Some (shrincs_slh_encode_fors (shrincs_slh_fors_sign shrincs_slh_sha256 pp sk a
    (shrincs_slh_sha256_fors_indices message))).
Proof.
set sig := shrincs_slh_fors_sign shrincs_slh_sha256 pp sk a (shrincs_slh_sha256_fors_indices message).
have he (j : 'I_10) : tval (shrincs_slh_encode_fors_component (tnth sig j)) =
  shrincs_slh_spec_fors_component sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) (shrincs_slh_spec_fors_index message j).
{ rewrite /sig /shrincs_slh_fors_sign tnth_mktuple shrincs_slh_sha256_fors_index_eq.
  apply: shrincs_slh_sha256_fors_component_eq.
  exact: shrincs_slh_spec_fors_index_range (ltn_ord j). }
clearbody sig.
have hrows : [seq tval (shrincs_slh_encode_fors_component c) | c <- sig] =
  [seq shrincs_slh_spec_fors_component sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) (shrincs_slh_spec_fors_index message j) | j <- iota 0 10].
{ apply: (@eq_from_nth _ [::]).
  - by rewrite !size_map size_tuple size_iota.
  - move=> j; rewrite size_map size_tuple => hj.
    rewrite (nth_map (zeros 16, [tuple of nseq 13 (zeros 16)])) ?size_tuple //.
    rewrite (nth_map 0) ?size_iota // nth_iota // add0n.
    have h := he (Ordinal hj).
    by rewrite (tnth_nth (zeros 16, [tuple of nseq 13 (zeros 16)])) in h. }
rewrite shrincs_slh_spec_fors_sign_eq.
have hb : flatten [seq shrincs_slh_spec_fors_component sk pp (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2) (shrincs_slh_spec_fors_index message j) | j <- iota 0 10] = tval (shrincs_slh_encode_fors sig).
{ rewrite -hrows.
  change (flatten [seq tval (shrincs_slh_encode_fors_component c) | c <- sig] = flatten [seq tval c | c <- [seq shrincs_slh_encode_fors_component c | c <- sig]]).
  exact (f_equal (@flatten UInt8) (@map_comp shrincs_slh_byte_fors_component (Bytes 224) (seq UInt8) (fun c => tval c) shrincs_slh_encode_fors_component sig)). }
by rewrite hb slice_all.
Qed.

Lemma shrincs_slh_sha256_fors_component_slice
    (sig : shrincs_slh_byte_fors_signature) (j : 'I_10) :
  slice (shrincs_slh_encode_fors sig) (j * 224) 224 =
  shrincs_slh_encode_fors_component (tnth sig j).
Proof.
rewrite /shrincs_slh_encode_fors slice_flatten_rows.
change (nth (zeros 224) [seq shrincs_slh_encode_fors_component c | c <- sig] j = shrincs_slh_encode_fors_component (tnth sig j)).
by rewrite (nth_map (zeros 16, [tuple of nseq 13 (zeros 16)])) ?size_tuple ?ltn_ord // (tnth_nth (zeros 16, [tuple of nseq 13 (zeros 16)])).
Qed.

Lemma shrincs_slh_sha256_fors_secret_slice (sig : shrincs_slh_byte_fors_signature)
    (i : 'I_10) :
  slice (shrincs_slh_encode_fors sig) (i * 16 * (13 + 1)) 16 = (tnth sig i).1.
Proof.
have h := f_equal (fun row : Bytes 224 => slice row 0 16)
  (shrincs_slh_sha256_fors_component_slice sig i).
rewrite slice_slice // addn0 /shrincs_slh_encode_fors_component slice_cat_head in h.
by rewrite -mulnA.
Qed.

Lemma shrincs_slh_sha256_fors_auth_slice (sig : shrincs_slh_byte_fors_signature)
    (i : 'I_10) j : j < 13 ->
  slice (shrincs_slh_encode_fors sig) (i * 16 * (13 + 1) + 16 * (j + 1)) 16 =
  nth (zeros 16) (tnth sig i).2 j.
Proof.
move=> hj.
have hb : 16 * (j + 1) + 16 <= 224 by apply/leP; move/ltP: hj; rewrite !mulnE !addnE; lia.
have h := f_equal (fun row : Bytes 224 => slice row (16 * (j + 1)) 16)
  (shrincs_slh_sha256_fors_component_slice sig i).
rewrite (slice_slice _ _ hb) /shrincs_slh_encode_fors_component in h.
have ho : 16 * (j + 1) = 16 + j * 16 by rewrite mulnDr muln1 mulnC addnC.
rewrite ho slice_cat_tail slice_flatten_rows in h.
by rewrite -mulnA ho.
Qed.

Lemma shrincs_slh_foldl_eq (T U : Type) (p : pred U)
    (f g : T -> U -> T) (xs : seq U) (x : T) :
  (forall v j, p j -> f v j = g v j) -> all p xs ->
  foldl f x xs = foldl g x xs.
Proof.
move=> he.
elim: xs x => [|j js ih] x //= /andP [hj hjs].
by rewrite he // ih.
Qed.

Definition shrincs_slh_spec_fors_root (signature : Bytes FORS_SIGNATURE_SIZE)
    (message : Bytes FORS_DIGEST_SIZE) (pp : Bytes 16) (a : shrincs_slh_coord) i :=
  let index := shrincs_slh_spec_fors_index message i in
  foldl (fun (node : Bytes 16) j =>
    let parent := ForsTree (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)
      (uint U32 (j + 1)) (uint U32 (index %/ expn 2 (j + 1))) in
    let sibling := slice signature (i * 16 * (13 + 1) + 16 * (j + 1)) 16 in
    if (index %/ expn 2 j) %% 2 == 1 then
      H pp parent [tuple of sibling ++ node]
    else H pp parent [tuple of node ++ sibling])
    (F pp (ForsTree (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)
      (uint U32 0) (uint U32 index)) (slice signature (i * 16 * (13 + 1)) 16))
    (iota 0 13).

Lemma shrincs_slh_sha256_fors_root_eq pp a message
    (sig : shrincs_slh_byte_fors_signature) (i : 'I_10) :
  shrincs_slh_merkle_recover (shrincs_slh_fors_hash shrincs_slh_sha256 pp a)
    13 (shrincs_slh_fors_index (shrincs_slh_sha256_fors_indices message) i) (tnth sig i).2
    (slh_hash shrincs_slh_sha256 pp (shrincs_slh_fors_address a 0
      (shrincs_slh_fors_index (shrincs_slh_sha256_fors_indices message) i)) [:: (tnth sig i).1]) =
  shrincs_slh_spec_fors_root (shrincs_slh_encode_fors sig) message pp a i.
Proof.
rewrite shrincs_slh_sha256_fors_index_eq /shrincs_slh_spec_fors_root
  shrincs_slh_sha256_fors_secret_slice /shrincs_slh_merkle_recover.
apply: (shrincs_slh_foldl_eq (p:=fun j => j < 13)).
- move=> v j hj.
  rewrite /shrincs_slh_merkle_step (shrincs_slh_sha256_fors_auth_slice _ _ hj).
  have hj' : j < size (tnth sig i).2 by rewrite size_tuple.
  rewrite (set_nth_default (zeros 16) _ hj') modn2 addn1.
  case: odd; reflexivity.
- apply/allP => j; rewrite mem_iota add0n => /andP [_ hj].
  exact: hj.
Qed.

Lemma shrincs_slh_foldl_cat_map (T U : Type) (f : U -> seq T) xs acc :
  foldl (fun a i => a ++ f i) acc xs = acc ++ flatten [seq f i | i <- xs].
Proof.
by elim: xs acc => [|i xs ih] acc /=; rewrite ?cats0 // ih catA.
Qed.

Lemma shrincs_slh_flatten_map_tuple m n (f : nat -> Bytes n) :
  flatten [seq tval row | row <- [tuple of [seq f i | i <- iota 0 m]]] =
  flatten [seq tval (f i) | i <- iota 0 m].
Proof.
exact (f_equal (@flatten UInt8)
  (esym (@map_comp nat (Bytes n) (seq UInt8) (fun row => tval row) f (iota 0 m)))).
Qed.

Lemma shrincs_slh_sha256_fors_recover_eq pp a message
    (sig : shrincs_slh_byte_fors_signature) :
  shrincs_slh_fors_recover shrincs_slh_sha256 pp a
    (shrincs_slh_sha256_fors_indices message) sig =
  fors_pubkey_from_sig (shrincs_slh_encode_fors sig) message pp
    (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2).
Proof.
rewrite /shrincs_slh_fors_recover.
set roots := [tuple _ | _ < _].
pose g := shrincs_slh_spec_fors_root (shrincs_slh_encode_fors sig) message pp a.
have he (i : 'I_10) : tnth roots i = g i.
{ rewrite /roots tnth_mktuple.
  exact: shrincs_slh_sha256_fors_root_eq. }
have hr : roots = [tuple of [seq g i | i <- iota 0 10]].
{ apply: eq_from_tnth => i.
  rewrite he.
  by rewrite (shrincs_slh_tnth_map_iota _ (zeros 16)). }
clearbody roots.
change (T_k pp (ForsRoots (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2))
  (slice (flatten [seq tval node | node <- roots]) 0 160) =
  fors_pubkey_from_sig (shrincs_slh_encode_fors sig) message pp
    (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)).
rewrite /fors_pubkey_from_sig.
apply (f_equal (fun bytes : seq UInt8 => T_k pp
  (ForsRoots (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)) (slice bytes 0 160))).
set f := (fun (acc : seq UInt8) (i : nat) => acc ++ _).
have hf acc i : f acc i = acc ++ g i.
{ rewrite /f /g /shrincs_slh_spec_fors_root /shrincs_slh_spec_fors_index.
  reflexivity. }
clearbody f g.
have hfold := shrincs_slh_foldl_eq (p:=predT) (f:=f)
  (g:=fun acc i => acc ++ g i) (xs:=iota 0 10) [::] (fun acc i _ => hf acc i).
have hp : all predT (iota 0 10) by rewrite all_predT.
rewrite (hfold hp) shrincs_slh_foldl_cat_map cat0s hr.
exact: shrincs_slh_flatten_map_tuple.
Qed.

Lemma shrincs_slh_sha256_tree_shift i :
  (0 <= Z.of_nat i < 2^64)%Z ->
  wrepr U64 (wunsigned (uint U64 i) / 512) = uint U64 (i %/ 512) /\
  wrepr U32 (wunsigned (uint U64 i) mod 512) = uint U32 (i %% 512).
Proof.
move=> hi.
have hi' : (0 <= Z.of_nat i < wbase U64)%Z := hi.
rewrite /uint (wunsigned_repr_small hi').
by rewrite (divnZE i (b:=512) isT) (modnZE i (b:=512) isT).
Qed.

Lemma shrincs_slh_sha256_layer_leaf_range index :
  (0 <= Z.of_nat (index %% 512) < 2^32)%Z.
Proof.
have h := ltn_pmod index (isT : 0 < 512).
have hz := Znat.Nat2Z.is_nonneg (index %% 512).
have hlt : (Z.of_nat (index %% 512) < Z.of_nat 512)%Z.
{ apply Znat.Nat2Z.inj_lt. exact: (elimT ltP h). }
lia.
Qed.

Lemma shrincs_slh_sha256_layer_tree_range index :
  (0 <= Z.of_nat (index %/ 512) < 2^64)%Z ->
  (0 <= Z.of_nat (index %/ 512 %/ 512) < 2^64)%Z.
Proof.
move=> hi.
rewrite (divnZE (index %/ 512) (b:=512) isT).
split.
- apply Z.div_pos; lia.
- apply Z.div_lt_upper_bound; lia.
Qed.

Definition shrincs_slh_digest_index (tree : UInt64) (leaf : UInt32) :=
  (Z.to_nat (wunsigned tree) * 512 + Z.to_nat (wunsigned leaf))%nat.

Lemma shrincs_slh_digest_index_parts tree leaf :
  (0 <= wunsigned leaf < 512)%Z ->
  shrincs_slh_digest_index tree leaf %/ 512 = Z.to_nat (wunsigned tree) /\
  shrincs_slh_digest_index tree leaf %% 512 = Z.to_nat (wunsigned leaf).
Proof.
move=> hl.
have hleaf : Z.to_nat (wunsigned leaf) < 512.
{ apply/ltP.
  change (Z.to_nat (wunsigned leaf) < Z.to_nat 512)%coq_nat.
  apply (proj1 (Znat.Z2Nat.inj_lt (wunsigned leaf) 512 hl.1 ltac:(lia))).
  exact hl.2. }
by rewrite /shrincs_slh_digest_index divnMDl // divn_small // addn0 modnMDl modn_small.
Qed.

Lemma shrincs_slh_digest_index_coordinates tree leaf :
  (0 <= wunsigned leaf < 512)%Z ->
  uint U64 (shrincs_slh_digest_index tree leaf %/ 512) = tree /\
  uint U32 (shrincs_slh_digest_index tree leaf %% 512) = leaf /\
  (0 <= Z.of_nat (shrincs_slh_digest_index tree leaf %/ 512) < 2^64)%Z.
Proof.
move=> hl.
have [htree hleaf] := shrincs_slh_digest_index_parts tree hl.
have ht := wunsigned_range tree.
rewrite htree hleaf /uint !Znat.Z2Nat.id ?wrepr_unsigned //.
- exact ht.1.
- exact hl.1.
Qed.

Lemma shrincs_slh_digest_index_range tree leaf :
  (0 <= wunsigned tree < 2^36)%Z ->
  (0 <= wunsigned leaf < 2^9)%Z ->
  (0 <= Z.of_nat (shrincs_slh_digest_index tree leaf) < 2^45)%Z.
Proof.
move=> ht hl.
rewrite /shrincs_slh_digest_index addnE mulnE
  Znat.Nat2Z.inj_add Znat.Nat2Z.inj_mul !Znat.Z2Nat.id; lia.
Qed.

Lemma shrincs_slh_uint_unsigned ws (x : word ws) :
  uint ws (Z.to_nat (wunsigned x)) = x.
Proof.
rewrite /uint Znat.Z2Nat.id ?wrepr_unsigned //.
exact: (wunsigned_range x).1.
Qed.

Lemma shrincs_slh_spec_digest_index_range R pp root message :
  let: (_, tree, leaf) := slh_dsa_digest_message R pp root message in
  shrincs_slh_digest_index tree leaf < expn 2 (slh_xmss_height * slh_layer_count).
Proof.
have hd := shrincs_slh_spec_digest_range R pp root message.
change (let: (_, t, l) := slh_dsa_digest_message R pp root message in
  (0 <= wunsigned t < 2^36)%Z /\ (0 <= wunsigned l < 2^9)%Z) in hd.
case he: (slh_dsa_digest_message R pp root message) => [[digest tree] leaf].
rewrite he in hd.
have hi := shrincs_slh_digest_index_range hd.1 hd.2.
apply/ltP.
apply Znat.Nat2Z.inj_lt.
rewrite Z_of_nat_expn2.
exact hi.2.
Qed.
