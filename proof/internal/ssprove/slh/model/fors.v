(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.model.fors

    Each FORS component reveals one secret and authenticates its hash. Leaf
    coordinates include the tree offset; recovery compresses the ten roots. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.address model.merkle.

Unset Implicit Arguments.

Definition shrincs_slh_fors_indices :=
  slh_fors_count.-tuple 'I_(2 ^ slh_fors_height).

Section Fors.
Context (P : slh_params).

Definition shrincs_slh_fors_secret pp sk a i :=
  slh_prf P pp sk (shrincs_slh_fors_prf_address a i).
Definition shrincs_slh_fors_leaf pp sk a i :=
  slh_hash P pp (shrincs_slh_fors_address a 0 i)
    [:: shrincs_slh_fors_secret pp sk a i].
Definition shrincs_slh_fors_hash pp a h i l r :=
  slh_hash P pp (shrincs_slh_fors_address a h i) [:: l; r].
Definition shrincs_slh_fors_node pp sk a :=
  shrincs_slh_node (shrincs_slh_fors_leaf pp sk a) (shrincs_slh_fors_hash pp a).

Definition shrincs_slh_fors_index (indices : shrincs_slh_fors_indices)
    (j : 'I_slh_fors_count) : nat :=
  (j * 2 ^ slh_fors_height + tnth indices j)%nat.

Definition shrincs_slh_fors_auth pp sk a index :
    slh_fors_height.-tuple (slh_N P) :=
  Tuple (introT eqP (shrincs_slh_auth_length (shrincs_slh_fors_leaf pp sk a)
    (shrincs_slh_fors_hash pp a) slh_fors_height index)).

Definition shrincs_slh_fors_sign pp sk a (indices : shrincs_slh_fors_indices) :
    shrincs_slh_fors_signature P :=
  [tuple let index := shrincs_slh_fors_index indices j in
    (shrincs_slh_fors_secret pp sk a index, shrincs_slh_fors_auth pp sk a index)
    | j < slh_fors_count].

Definition shrincs_slh_fors_recover pp a (indices : shrincs_slh_fors_indices)
    (signature : shrincs_slh_fors_signature P) :=
  slh_hash P pp (shrincs_slh_fors_roots_address a)
    [tuple let index := shrincs_slh_fors_index indices j in
      let component := tnth signature j in
      shrincs_slh_merkle_recover (shrincs_slh_fors_hash pp a)
        slh_fors_height index component.2
        (slh_hash P pp (shrincs_slh_fors_address a 0 index) [:: component.1])
      | j < slh_fors_count].

Definition shrincs_slh_fors_public pp sk a :=
  slh_hash P pp (shrincs_slh_fors_roots_address a)
    [tuple shrincs_slh_fors_node pp sk a slh_fors_height j | j < slh_fors_count].

Lemma shrincs_slh_fors_index_root indices j :
  shrincs_slh_fors_index indices j %/ 2 ^ slh_fors_height = j.
Proof.
rewrite /shrincs_slh_fors_index divnMDl //.
by rewrite divn_small ?ltn_ord // addn0.
Qed.

Lemma shrincs_slh_fors_correct pp sk a indices :
  shrincs_slh_fors_recover pp a indices (shrincs_slh_fors_sign pp sk a indices) =
  shrincs_slh_fors_public pp sk a.
Proof.
rewrite /shrincs_slh_fors_recover /shrincs_slh_fors_public.
congr (slh_hash _ _ _ _).
apply: congr1.
apply: eq_from_tnth => j.
rewrite !tnth_mktuple /=.
change (shrincs_slh_merkle_recover (shrincs_slh_fors_hash pp a)
  slh_fors_height (shrincs_slh_fors_index indices j)
  (shrincs_slh_auth (shrincs_slh_fors_leaf pp sk a) (shrincs_slh_fors_hash pp a)
    slh_fors_height (shrincs_slh_fors_index indices j))
  (shrincs_slh_fors_leaf pp sk a (shrincs_slh_fors_index indices j)) =
  shrincs_slh_fors_node pp sk a slh_fors_height j).
by rewrite shrincs_slh_merkle_correct shrincs_slh_fors_index_root.
Qed.

End Fors.
