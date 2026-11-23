(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.model.wots

    WOTS-TW signatures are tuples of chain nodes. Recovery continues every
    chain at its encoded message digit before compressing the chain ends. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs.internal.ssprove.slh Require Import params model.address.

Unset Implicit Arguments.

Section Wots.
Context (P : slh_params).

Definition shrincs_slh_chain (pp : slh_PP P) (a : shrincs_slh_coord) :=
  chainc (slh_PP P) (slh_N P) slh_chain_base
    (fun pp i j x => slh_hash P pp (shrincs_slh_wots_hash_address a i j) [:: x]) pp.

Definition shrincs_slh_wots_secrets (pp : slh_PP P) (sk : slh_Key P)
    (a : shrincs_slh_coord) : shrincs_slh_wots_signature P :=
  [tuple slh_prf P pp sk (shrincs_slh_wots_prf_address a i)
    | i < slh_chain_count].

Definition shrincs_slh_wots_public (pp : slh_PP P) (a : shrincs_slh_coord)
    (sk : shrincs_slh_wots_signature P) : slh_N P :=
  slh_hash P pp (shrincs_slh_wots_pk_address a)
    [tuple shrincs_slh_chain pp a i (tnth sk i) 0 slh_chain_base.-1
      | i < slh_chain_count].

Definition shrincs_slh_wots_sign (pp : slh_PP P) (a : shrincs_slh_coord)
    (message : slh_N P) (sk : shrincs_slh_wots_signature P) :
    shrincs_slh_wots_signature P :=
  [tuple shrincs_slh_chain pp a i (tnth sk i) 0
    (tnth (slh_encode P message) i) | i < slh_chain_count].

Definition shrincs_slh_wots_recover (pp : slh_PP P) (a : shrincs_slh_coord)
    (message : slh_N P) (signature : shrincs_slh_wots_signature P) : slh_N P :=
  slh_hash P pp (shrincs_slh_wots_pk_address a)
    [tuple let digit := tnth (slh_encode P message) i in
      shrincs_slh_chain pp a i (tnth signature i) digit (slh_chain_base.-1 - digit)
      | i < slh_chain_count].

Lemma shrincs_slh_wots_correct pp a message sk :
  shrincs_slh_wots_recover pp a message (shrincs_slh_wots_sign pp a message sk) =
  shrincs_slh_wots_public pp a sk.
Proof.
rewrite /shrincs_slh_wots_recover /shrincs_slh_wots_public.
congr (slh_hash _ _ _ _).
apply: congr1.
apply: eq_from_tnth => i.
rewrite !tnth_mktuple /shrincs_slh_chain.
symmetry.
have hd : tnth (slh_encode P message) i <= slh_chain_base.-1.
{ exact: (ltn_ord (tnth (slh_encode P message) i)). }
have := chainc_split (slh_PP P) (slh_N P) slh_chain_base
  (fun pp i j x => slh_hash P pp (shrincs_slh_wots_hash_address a i j) [:: x])
  pp i (tnth sk i) 0 (tnth (slh_encode P message) i) slh_chain_base.-1
  (leq0n _) hd.
by rewrite !subn0.
Qed.

End Wots.
