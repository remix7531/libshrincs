(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.fors_eq

    The FORS part of the model reads the key table only through the FORS
    secret addresses; two tables that agree there give the same FORS values. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  model.merkle model.xmss model.fors bridge.table games.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Section ForsEq.
Context (pp : bytes 16) (K1 K2 : shrincs_slh_secret_table).
Context (hK : forall a i, getm K1 (shrincs_slh_fors_prf_address a i) =
  getm K2 (shrincs_slh_fors_prf_address a i)).

Lemma fors_secret_eq a i :
  shrincs_slh_fors_secret shrincs_slh_table pp K1 a i =
  shrincs_slh_fors_secret shrincs_slh_table pp K2 a i.
Proof.
rewrite /shrincs_slh_fors_secret.
change (odflt (zeros 16) (getm K1 (shrincs_slh_fors_prf_address a i)) =
  odflt (zeros 16) (getm K2 (shrincs_slh_fors_prf_address a i))).
by rewrite hK.
Qed.

Lemma fors_leaf_eq a :
  shrincs_slh_fors_leaf shrincs_slh_table pp K1 a =
  shrincs_slh_fors_leaf shrincs_slh_table pp K2 a.
Proof.
apply: boolp.funext => i.
by rewrite /shrincs_slh_fors_leaf fors_secret_eq.
Qed.

Lemma fors_node_eq a :
  shrincs_slh_fors_node shrincs_slh_table pp K1 a =
  shrincs_slh_fors_node shrincs_slh_table pp K2 a.
Proof.
by rewrite /shrincs_slh_fors_node fors_leaf_eq.
Qed.

Lemma fors_public_eq a :
  shrincs_slh_fors_public shrincs_slh_table pp K1 a =
  shrincs_slh_fors_public shrincs_slh_table pp K2 a.
Proof.
by rewrite /shrincs_slh_fors_public fors_node_eq.
Qed.

Lemma fors_auth_eq a index :
  shrincs_slh_fors_auth shrincs_slh_table pp K1 a index =
  shrincs_slh_fors_auth shrincs_slh_table pp K2 a index.
Proof.
apply: val_inj.
by rewrite /shrincs_slh_fors_auth /= fors_leaf_eq.
Qed.

Lemma fors_sign_eq a indices :
  shrincs_slh_fors_sign shrincs_slh_table pp K1 a indices =
  shrincs_slh_fors_sign shrincs_slh_table pp K2 a indices.
Proof.
apply: eq_from_tnth => j.
rewrite /shrincs_slh_fors_sign !tnth_mktuple.
by rewrite fors_secret_eq fors_auth_eq.
Qed.

End ForsEq.
