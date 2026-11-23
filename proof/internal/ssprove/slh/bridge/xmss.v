(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.xmss

    Literal XMSS signatures contain the WOTS signature followed by nine
    siblings. Recovery follows the same addressed nodes up to the root. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia.
From Shrincs Require Import spec.
From Shrincs.internal.ssprove Require Import shape fxmss.model.auth.
From Shrincs.internal.ssprove.slh Require Import bridge.nodes bridge.wots.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Definition shrincs_slh_spec_xmss_honest_node sk pk layer tree h i : Bytes 16 :=
  odflt (zeros 16) (xmss_node sk (wrepr U32 i) (uint U32 h) pk layer tree).

Lemma shrincs_slh_spec_xmss_honest_node_eq sk pk layer tree h i :
  shrincs_slh_spec_node_range h i ->
  xmss_node sk (wrepr U32 i) (uint U32 h) pk layer tree =
    Some (shrincs_slh_spec_xmss_honest_node sk pk layer tree h i).
Proof.
move=> hs.
have [node hn] := shrincs_slh_spec_xmss_node_total sk pk layer tree hs.
by rewrite /shrincs_slh_spec_xmss_honest_node hn.
Qed.

Definition shrincs_slh_spec_xmss_sibling sk pk layer tree i j :=
  shrincs_slh_spec_xmss_honest_node sk pk layer tree j
    (Z.lxor (shrincs_fxmss_spec_ancestor i j) 1).

Definition shrincs_slh_spec_xmss_auth sk pk layer tree i :=
  [seq shrincs_slh_spec_xmss_sibling sk pk layer tree i j | j <- iota 0 9].

Definition shrincs_slh_spec_xmss_append sk pk layer tree i
    (signature : option (seq UInt8)) j :=
  if signature is Some sig then
    if xmss_node sk (wrepr U32 (Z.lxor (shrincs_fxmss_spec_ancestor i j) 1))
      (uint U32 j) pk layer tree is Some sibling then Some (sig ++ sibling)
    else None
  else None.

Lemma shrincs_slh_spec_xmss_append_fold sk pk layer tree i sig js :
  (0 <= i < 2^32)%Z -> all (fun j => j < 32) js ->
  foldl (shrincs_slh_spec_xmss_append sk pk layer tree i) (Some sig) js =
    Some (sig ++ flatten [seq tval (shrincs_slh_spec_xmss_sibling sk pk layer tree i j)
      | j <- js]).
Proof.
move=> hi.
elim: js sig => [|j js ih] sig; first by rewrite /= cats0.
move/andP=> [/ltP hj hjs].
have hc := shrincs_slh_spec_node_ancestor hi (Nat.lt_le_incl _ _ hj).
have hs := shrincs_slh_spec_node_sibling hc hj.
cbn [foldl map flatten].
rewrite /shrincs_slh_spec_xmss_append (shrincs_slh_spec_xmss_honest_node_eq sk pk layer tree hs).
rewrite (ih _ hjs).
by rewrite catA.
Qed.

Lemma shrincs_slh_spec_xmss_sign_eq message sk pk layer tree i :
  (0 <= i < 2^32)%Z ->
  xmss_sign message sk (wrepr U32 i) pk layer tree =
    Some (slice (wots_tw_sign message sk pk layer tree (wrepr U32 i) ++
      flatten [seq tval n | n <- shrincs_slh_spec_xmss_auth sk pk layer tree i])
      0 SPHX_XMSS_SIGNATURE_SIZE).
Proof.
move=> hi.
rewrite /xmss_sign wunsigned_repr_small //.
change ((if foldl (shrincs_slh_spec_xmss_append sk pk layer tree i)
  (Some (tval (wots_tw_sign message sk pk layer tree (wrepr U32 i)))) (iota 0 9)
  is Some sig then Some (slice sig 0 SPHX_XMSS_SIGNATURE_SIZE) else None) =
  Some (slice (wots_tw_sign message sk pk layer tree (wrepr U32 i) ++
    flatten [seq tval n | n <- shrincs_slh_spec_xmss_auth sk pk layer tree i])
    0 SPHX_XMSS_SIGNATURE_SIZE)).
have hall : all (fun j => j < 32) (iota 0 9).
{ apply/allP=> j; rewrite mem_iota add0n; move/andP=> [_ /ltP hj]; apply/ltP; lia. }
rewrite (shrincs_slh_spec_xmss_append_fold sk pk layer tree _ hi hall).
by rewrite /shrincs_slh_spec_xmss_auth -map_comp.
Qed.

Lemma shrincs_slh_spec_xmss_auth_nth sk pk layer tree i j :
  j < 9 ->
  nth (zeros 16) (shrincs_slh_spec_xmss_auth sk pk layer tree i) j =
    shrincs_slh_spec_xmss_sibling sk pk layer tree i j.
Proof.
move=> hj.
by rewrite /shrincs_slh_spec_xmss_auth (nth_map 0) ?size_iota // nth_iota // add0n.
Qed.

Definition shrincs_slh_spec_xmss_recover_step pk layer tree i
    (auth : seq UInt8) (node : Bytes 16) j :=
  let parent := XmssTree layer tree (uint U32 (j+1))
    (wrepr U32 (shrincs_fxmss_spec_ancestor i (j+1))) in
  let sibling := slice auth (j*16) 16 in
  if Z.eqb (shrincs_fxmss_spec_ancestor i j mod 2) 1 then
    H pk parent [tuple of sibling ++ node]
  else H pk parent [tuple of node ++ sibling].

Lemma shrincs_slh_spec_xmss_recover_step_eq sk pk layer tree i j :
  (0 <= i < 2^32)%Z -> j < 9 ->
  shrincs_slh_spec_xmss_recover_step pk layer tree i
    (flatten [seq tval n | n <- shrincs_slh_spec_xmss_auth sk pk layer tree i])
    (shrincs_slh_spec_xmss_honest_node sk pk layer tree j (shrincs_fxmss_spec_ancestor i j)) j =
  shrincs_slh_spec_xmss_honest_node sk pk layer tree j.+1 (shrincs_fxmss_spec_ancestor i j.+1).
Proof.
move=> hi hj.
have hj32 : (j < 32)%coq_nat by move/ltP: hj; lia.
have hc := shrincs_slh_spec_node_ancestor hi (Nat.lt_le_incl _ _ hj32).
have hs := shrincs_slh_spec_node_sibling hc hj32.
have hp := shrincs_slh_spec_node_parent hc hj32.
have hn := shrincs_slh_spec_xmss_honest_node_eq sk pk layer tree hc.
have hsn := shrincs_slh_spec_xmss_honest_node_eq sk pk layer tree hs.
have he := shrincs_slh_spec_xmss_parent_node hc hj32 hn hsn.
rewrite (shrincs_slh_spec_xmss_honest_node_eq sk pk layer tree hp) in he.
rewrite /shrincs_slh_spec_xmss_recover_step slice_flatten_rows
  shrincs_slh_spec_xmss_auth_nth // !addn1 !shrincs_fxmss_spec_ancestor_succ.
by case: he.
Qed.

Lemma shrincs_slh_spec_xmss_recover_fold sk pk layer tree i count :
  (0 <= i < 2^32)%Z -> count <= 9 ->
  foldl (shrincs_slh_spec_xmss_recover_step pk layer tree i
    (flatten [seq tval n | n <- shrincs_slh_spec_xmss_auth sk pk layer tree i]))
    (shrincs_slh_spec_xmss_honest_node sk pk layer tree 0 i) (iota 0 count) =
  shrincs_slh_spec_xmss_honest_node sk pk layer tree count
    (shrincs_fxmss_spec_ancestor i count).
Proof.
move=> hi.
elim: count => [|count ih] hc.
- by rewrite shrincs_fxmss_spec_ancestor_zero.
- rewrite -{1}[count.+1]addn1 iotaD foldl_cat add0n (ih (ltnW hc)).
  cbn [foldl iota].
  exact: shrincs_slh_spec_xmss_recover_step_eq hi hc.
Qed.

Lemma shrincs_slh_spec_xmss_honest_leaf sk pk layer tree i :
  shrincs_slh_spec_xmss_honest_node sk pk layer tree 0 i =
    wots_tw_pubkey_gen sk pk layer tree (wrepr U32 i).
Proof. reflexivity. Qed.

(* Equality elimination otherwise expands the concrete signing and recovery
   trees before the byte-slice proof (over 300 seconds in the prover). *)
Local Opaque wots_tw_sign xmss_pubkey_from_sig shrincs_slh_spec_xmss_honest_node.

Lemma shrincs_slh_spec_xmss_correct message sk pk layer tree i signature :
  (0 <= i < 2^32)%Z ->
  xmss_sign message sk (wrepr U32 i) pk layer tree = Some signature ->
  xmss_pubkey_from_sig (wrepr U32 i) signature message pk layer tree =
    shrincs_slh_spec_xmss_honest_node sk pk layer tree 9
      (shrincs_fxmss_spec_ancestor i 9).
Proof.
move=> hi.
rewrite shrincs_slh_spec_xmss_sign_eq //.
move=> he.
have hs := congr1 (@odflt _ (zeros SPHX_XMSS_SIGNATURE_SIZE)) he.
change (slice (wots_tw_sign message sk pk layer tree (wrepr U32 i) ++
  flatten [seq tval n | n <- shrincs_slh_spec_xmss_auth sk pk layer tree i])
  0 SPHX_XMSS_SIGNATURE_SIZE = signature) in hs.
rewrite -hs.
set auth := concat [tuple of [seq shrincs_slh_spec_xmss_sibling sk pk layer tree i j
  | j <- iota 0 9]].
set ws := wots_tw_sign message sk pk layer tree (wrepr U32 i).
change (xmss_pubkey_from_sig (wrepr U32 i) (slice [tuple of ws ++ auth] 0 704)
  message pk layer tree = shrincs_slh_spec_xmss_honest_node sk pk layer tree 9
  (shrincs_fxmss_spec_ancestor i 9)).
Local Transparent xmss_pubkey_from_sig.
rewrite slice_all /xmss_pubkey_from_sig.
change (foldl (shrincs_slh_spec_xmss_recover_step pk layer tree
  (wunsigned (wrepr U32 i)) (slice (ws ++ auth) 560 144))
  (wots_tw_pubkey_from_sig (slice (ws ++ auth) 0 560) message pk layer tree (wrepr U32 i))
  (iota 0 9) = shrincs_slh_spec_xmss_honest_node sk pk layer tree 9
    (shrincs_fxmss_spec_ancestor i 9)).
rewrite slice_cat_head.
have ht := slice_cat_tail ws (tval auth) 0 144.
change (slice (ws ++ auth) 560 144 = slice auth 0 144) in ht.
rewrite ht slice_all /ws shrincs_slh_spec_wots_correct wunsigned_repr_small //.
rewrite -shrincs_slh_spec_xmss_honest_leaf.
exact: shrincs_slh_spec_xmss_recover_fold hi (leqnn 9).
Qed.

Lemma shrincs_slh_spec_xmss_total message sk pk layer tree i :
  (0 <= i < 2^32)%Z ->
  exists signature, xmss_sign message sk (wrepr U32 i) pk layer tree = Some signature.
Proof.
move=> hi.
rewrite shrincs_slh_spec_xmss_sign_eq //.
eexists; reflexivity.
Qed.

Lemma shrincs_slh_spec_xmss_correct_root message sk pk layer tree i signature :
  (0 <= i < 2^9)%Z ->
  xmss_sign message sk (wrepr U32 i) pk layer tree = Some signature ->
  xmss_pubkey_from_sig (wrepr U32 i) signature message pk layer tree =
    shrincs_slh_spec_xmss_honest_node sk pk layer tree 9 0.
Proof.
move=> hi hs.
have hi32 : (0 <= i < 2^32)%Z by lia.
rewrite (shrincs_slh_spec_xmss_correct hi32 hs).
by rewrite /shrincs_fxmss_spec_ancestor Z.div_small.
Qed.
