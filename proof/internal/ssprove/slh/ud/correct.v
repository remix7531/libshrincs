(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.correct

    Correctness of the hybrid signing: the nodes above the signed digit are
    plain hash steps, so the verifier recovers the hybrid chain ends. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  model.merkle model.xmss model.fors model.hypertree bridge.table games
  ud.model ud.games.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Section Correct.
Context (s : nat) (Y : shrincs_slh_coord -> nat -> nat -> option (bytes 16))
  (keys : shrincs_slh_secret_table) (pp : bytes 16).

Lemma ud_chain_node_from (a : shrincs_slh_coord) i d x0 k :
  ud_chain_node s Y pp a i d x0 (d + k) =
  shrincs_slh_chain shrincs_slh_table pp a i (ud_chain_node s Y pp a i d x0 d) d k.
Proof.
rewrite /ud_chain_node /shrincs_slh_chain.
have hr : minn s d <= d by exact: geq_minr.
have e : subn (addn d k) (minn s d) = addn (subn d (minn s d)) k.
{ by rewrite addnC -addnBA // addnC. }
rewrite e chainc_cat.
have e2 : addn (minn s d) (subn d (minn s d)) = d := subnKC hr.
rewrite e2.
reflexivity.
Qed.

Lemma ud_wots_recover (a : shrincs_slh_coord) (m : bytes 16) :
  shrincs_slh_wots_recover shrincs_slh_table pp a m (ud_wots_sign s Y keys pp a m) =
  ud_leaf s Y keys pp a m.
Proof.
rewrite /shrincs_slh_wots_recover /ud_leaf /ud_ends.
change (slh_hash shrincs_slh_table pp (shrincs_slh_wots_pk_address a) _) with
  (shrincs_slh_sha256_hash pp (shrincs_slh_wots_pk_address a)
    (tval [tuple let digit := tnth (slh_encode shrincs_slh_table m) i in
      shrincs_slh_chain shrincs_slh_table pp a i
        (tnth (ud_wots_sign s Y keys pp a m) i) digit (slh_chain_base.-1 - digit)
      | i < slh_chain_count])).
congr (shrincs_slh_sha256_hash pp _ _).
symmetry.
apply: (eq_from_nth (x0 := zeros 16)).
- by rewrite size_map size_iota size_tuple.
- move=> i hi.
  rewrite size_tuple in hi.
  have hi' : i < slh_chain_count := hi.
  rewrite (nth_map 0) ?size_iota //.
  rewrite nth_iota // add0n.
  rewrite -[i]/(nat_of_ord (Ordinal hi')) -tnth_nth.
  rewrite tnth_mktuple /ud_wots_sign tnth_mktuple.
  have hd : tnth (slh_encode shrincs_slh_table m) (Ordinal hi') <= slh_chain_base.-1.
  { exact: (ltn_ord (tnth (slh_encode shrincs_slh_table m) (Ordinal hi'))). }
  rewrite -(ud_digit_tnth m (Ordinal hi')).
  have hd' : ud_digit m (Ordinal hi') <= slh_chain_base.-1.
  { by rewrite ud_digit_tnth. }
  have hf := ud_chain_node_from a (Ordinal hi') (ud_digit m (Ordinal hi'))
    (ud_secret keys a (Ordinal hi'))
    (slh_chain_base.-1 - ud_digit m (Ordinal hi')).
  rewrite (subnKC hd') in hf.
  rewrite hf.
  reflexivity.
Qed.

Definition ud_leaf_fn (msgf : nat -> bytes 16) (l t : nat) (p : nat) : bytes 16 :=
  ud_leaf s Y keys pp (l, t, p) (msgf (addn (muln t (expn 2 slh_xmss_height)) p)).

Lemma ud_xnode_node (msgf : nat -> bytes 16) l t h p :
  ud_xnode s Y keys pp msgf l t h p =
  shrincs_slh_node (ud_leaf_fn msgf l t)
    (shrincs_slh_xmss_hash shrincs_slh_table pp (l, t, 0)) h p.
Proof.
elim: h p => [|h ih] p //=.
by rewrite !ih.
Qed.

Lemma ud_xmss_recover l t k (m : bytes 16) :
  k < expn 2 slh_xmss_height ->
  m = ud_msg s Y keys pp l (addn (muln t (expn 2 slh_xmss_height)) k) ->
  shrincs_slh_xmss_recover shrincs_slh_table pp (l, t, k) m
    (ud_xmss_sign s Y keys pp (l, t, k) m) =
  ud_xnode s Y keys pp (ud_msg s Y keys pp l) l t slh_xmss_height 0.
Proof.
move=> hk hm.
rewrite /shrincs_slh_xmss_recover /ud_xmss_sign.
cbn [fst snd].
rewrite ud_wots_recover.
have hleaf : ud_leaf s Y keys pp (l, t, k) m =
  ud_leaf_fn (ud_msg s Y keys pp l) l t k by rewrite /ud_leaf_fn -hm.
have hauth : ud_auth s Y keys pp l t k =
  shrincs_slh_auth (ud_leaf_fn (ud_msg s Y keys pp l) l t)
    (shrincs_slh_xmss_hash shrincs_slh_table pp (l, t, 0)) slh_xmss_height k.
{ rewrite /ud_auth /shrincs_slh_auth.
  apply: eq_map => j.
  exact: ud_xnode_node. }
rewrite hleaf.
change (shrincs_slh_merkle_recover
  (shrincs_slh_xmss_hash shrincs_slh_table pp (l, t, k)) slh_xmss_height k
  (ud_auth s Y keys pp l t k) (ud_leaf_fn (ud_msg s Y keys pp l) l t k) =
  ud_xnode s Y keys pp (ud_msg s Y keys pp l) l t slh_xmss_height 0).
rewrite hauth.
rewrite (shrincs_slh_merkle_correct (ud_leaf_fn (ud_msg s Y keys pp l) l t)
  (shrincs_slh_xmss_hash shrincs_slh_table pp (l, t, 0)) slh_xmss_height k).
rewrite (divn_small hk).
rewrite ud_xnode_node.
reflexivity.
Qed.

End Correct.
