(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.model.address

    Stateless hash addresses retain the layer, tree and keypair coordinates.
    FORS leaf and inner-node addresses share a tag and differ in height. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params.

Unset Implicit Arguments.

Definition shrincs_slh_address_of (a : shrincs_slh_coord)
    (tag x y : nat) : shrincs_slh_address :=
  (a.1.1, a.1.2, tag, a.2, x, y).

Definition shrincs_slh_wots_hash_address a i j :=
  shrincs_slh_address_of a 0 i j.
Definition shrincs_slh_wots_pk_address a :=
  shrincs_slh_address_of a 1 0 0.
Definition shrincs_slh_xmss_address (a : shrincs_slh_coord) h i :
    shrincs_slh_address := (a.1.1, a.1.2, 2, 0, h, i).
Definition shrincs_slh_fors_address a h i :=
  shrincs_slh_address_of a 3 h i.
Definition shrincs_slh_fors_roots_address a :=
  shrincs_slh_address_of a 4 0 0.
Definition shrincs_slh_wots_prf_address a i :=
  shrincs_slh_address_of a 5 i 0.
Definition shrincs_slh_fors_prf_address a i :=
  shrincs_slh_address_of a 6 0 i.

Lemma shrincs_slh_address_of_inj a a' tag tag' x x' y y' :
  shrincs_slh_address_of a tag x y = shrincs_slh_address_of a' tag' x' y' ->
  a = a' /\ tag = tag' /\ x = x' /\ y = y'.
Proof.
case: a => [[l t] k]; case: a' => [[l' t'] k'].
by case=> -> -> -> -> -> ->.
Qed.
