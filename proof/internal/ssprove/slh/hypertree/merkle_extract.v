(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.hypertree.merkle_extract

    First inconsistent node of a recovered Merkle path. If the path of a
    forged leaf recovers the honest node, some height recovers the honest
    node from inputs that differ from the honest children. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.merkle.
From Stdlib Require Import Lia.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Section Extract.
Context {N : eqType} (leaf : nat -> N) (hash : nat -> nat -> N -> N -> N).

Local Abbreviation node := (shrincs_slh_node leaf hash).

Definition shrincs_slh_path_value index (auth : seq N) (fl : N) k : N :=
  foldl (shrincs_slh_merkle_step hash index auth fl) fl (iota 0 k).

Lemma shrincs_slh_path_value0 index auth fl : shrincs_slh_path_value index auth fl 0 = fl.
Proof. by []. Qed.

Lemma shrincs_slh_path_valueS index auth fl k :
  shrincs_slh_path_value index auth fl k.+1 =
  shrincs_slh_merkle_step hash index auth fl
    (shrincs_slh_path_value index auth fl k) k.
Proof.
by rewrite /shrincs_slh_path_value -[k.+1]addn1 iotaD foldl_cat add0n.
Qed.

Lemma shrincs_slh_path_value_recover index auth fl height :
  shrincs_slh_merkle_recover hash height index auth fl =
  shrincs_slh_path_value index auth fl height.
Proof. by []. Qed.

(** Some height recovers the honest node while its inputs differ. *)
Lemma shrincs_slh_path_first_bad index auth fl height :
  shrincs_slh_path_value index auth fl height = node height (index %/ 2 ^ height) ->
  fl != leaf index ->
  exists2 j, j < height &
    shrincs_slh_path_value index auth fl j.+1 = node j.+1 (index %/ 2 ^ j.+1) /\
    orb (shrincs_slh_path_value index auth fl j != node j (index %/ 2 ^ j))
     (nth fl auth j != node j (shrincs_slh_sibling (index %/ 2 ^ j))).
Proof.
elim: height => [|k ih] hk hne.
- move: hk; rewrite /shrincs_slh_path_value /= expn0 divn1 => hk.
  by rewrite hk eqxx in hne.
- case hj: (shrincs_slh_path_value index auth fl k == node k (index %/ 2 ^ k)).
  + move/eqP: hj => hj.
    have [j hjk hbad] := ih hj hne.
    by exists j => //; exact: ltn_trans hjk (ltnSn k).
  + exists k => //.
    split; first exact: hk.
    by apply/orP; left; rewrite hj.
Qed.

End Extract.
