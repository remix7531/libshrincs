(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.model.merkle

    Complete binary trees use height/index addresses and bottom-up
    authentication paths. The index may include a FORS forest offset. *)

From mathcomp Require Import boot order.
From Shrincs.internal.ssprove.lib.math Require Import bin_tree merkle merkle_fold.
From Stdlib Require Import Lia.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Section CompleteTree.
Context {N : eqType}.
Context (leaf : nat -> N) (hash : nat -> nat -> N -> N -> N).

Fixpoint shrincs_slh_node (height index : nat) : N :=
  if height is h.+1 then
    hash h.+1 index (shrincs_slh_node h index.*2)
      (shrincs_slh_node h index.*2.+1)
  else leaf index.

Definition shrincs_slh_sibling (index : nat) : nat :=
  if odd index then index.-1 else index.+1.

Definition shrincs_slh_auth (height index : nat) : seq N :=
  [seq shrincs_slh_node j (shrincs_slh_sibling (index %/ 2 ^ j))
    | j <- iota 0 height].

Definition shrincs_slh_merkle_step (index : nat) (auth : seq N)
    (default node : N) (j : nat) : N :=
  let parent := index %/ 2 ^ j.+1 in
  let sibling := nth default auth j in
  if odd (index %/ 2 ^ j) then hash j.+1 parent sibling node
  else hash j.+1 parent node sibling.

Definition shrincs_slh_merkle_recover height index auth (node : N) :=
  foldl (shrincs_slh_merkle_step index auth node) node (iota 0 height).

Lemma shrincs_slh_auth_length height index :
  size (shrincs_slh_auth height index) = height.
Proof. by rewrite /shrincs_slh_auth size_map size_iota. Qed.

Lemma shrincs_slh_auth_nth default height index j :
  j < height ->
  nth default (shrincs_slh_auth height index) j =
  shrincs_slh_node j (shrincs_slh_sibling (index %/ 2 ^ j)).
Proof.
move=> hj.
by rewrite /shrincs_slh_auth (nth_map 0) ?size_iota // nth_iota.
Qed.

Lemma shrincs_slh_node_parent height index :
  (if odd index then
    hash height.+1 index./2
      (shrincs_slh_node height (shrincs_slh_sibling index))
      (shrincs_slh_node height index)
   else hash height.+1 index./2 (shrincs_slh_node height index)
      (shrincs_slh_node height (shrincs_slh_sibling index))) =
  shrincs_slh_node height.+1 index./2.
Proof.
rewrite /shrincs_slh_sibling.
have hi := odd_double_half index.
case ho: (odd index) hi => hi /=.
- (* The selected node is the right child. *)
  congr (hash _ _ _ _).
  + congr (shrincs_slh_node _ _).
    by rewrite -{1}hi add1n.
  + congr (shrincs_slh_node _ _).
    by rewrite -{1}hi add1n.
- (* The selected node is the left child. *)
  congr (hash _ _ _ _).
  + congr (shrincs_slh_node _ _).
    by rewrite -{1}hi add0n.
  + congr (shrincs_slh_node _ _).
    by rewrite -{1}hi add0n.
Qed.

Lemma shrincs_slh_merkle_fold height index default k :
  k <= height ->
  foldl (shrincs_slh_merkle_step index (shrincs_slh_auth height index) default)
    (leaf index) (iota 0 k) = shrincs_slh_node k (index %/ 2 ^ k).
Proof.
elim: k => [|k ih] hk; first by rewrite /= divn1.
rewrite -{1}[k.+1]addn1 iotaD foldl_cat add0n /= (ih (ltnW hk)).
rewrite /shrincs_slh_merkle_step shrincs_slh_auth_nth //.
have hd : index %/ 2 ^ k.+1 = (index %/ 2 ^ k)./2.
{ by rewrite expnSr divnMA divn2. }
by rewrite hd shrincs_slh_node_parent.
Qed.

Lemma shrincs_slh_merkle_correct height index :
  shrincs_slh_merkle_recover height index (shrincs_slh_auth height index)
    (leaf index) = shrincs_slh_node height (index %/ 2 ^ height).
Proof. exact: shrincs_slh_merkle_fold (leqnn height). Qed.

End CompleteTree.
