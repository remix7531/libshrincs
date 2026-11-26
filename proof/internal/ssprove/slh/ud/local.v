(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.local

    The honest message of a key at layer [l] depends on the key table only
    through the entries of the keys at the layers below [l] and the FORS
    secret entries. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  model.merkle model.xmss model.fors model.hypertree bridge.table games
  ud.model ud.games ud.fors_eq.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Section Local.
Context (s : nat) (pp : bytes 16) (T1 T2 : shrincs_slh_secret_table).

(** The entries of the keys below layer [l] and the FORS entries agree. *)
Definition below_agree (l : nat) : Prop :=
  (forall a i, a.1.1 < l ->
    getm T1 (shrincs_slh_wots_prf_address a i) =
      getm T2 (shrincs_slh_wots_prf_address a i)) /\
  (forall a i n, a.1.1 < l ->
    getm T1 (ud_address a i n) = getm T2 (ud_address a i n)) /\
  (forall a i, getm T1 (shrincs_slh_fors_prf_address a i) =
    getm T2 (shrincs_slh_fors_prf_address a i)).

Lemma ud_chain_node_cong (Y1 Y2 : shrincs_slh_coord -> nat -> nat -> option (bytes 16))
    a i d x01 x02 j :
  (forall n, Y1 a i n = Y2 a i n) -> x01 = x02 ->
  ud_chain_node s Y1 pp a i d x01 j = ud_chain_node s Y2 pp a i d x02 j.
Proof.
move=> hY hx.
rewrite /ud_chain_node /ud_chain_root.
rewrite hY hx.
reflexivity.
Qed.

Lemma ud_leaf_local a m :
  (forall i, getm T1 (shrincs_slh_wots_prf_address a i) =
    getm T2 (shrincs_slh_wots_prf_address a i)) ->
  (forall i n, getm T1 (ud_address a i n) = getm T2 (ud_address a i n)) ->
  ud_leaf s (ud_lookup T1) T1 pp a m = ud_leaf s (ud_lookup T2) T2 pp a m.
Proof.
move=> hp hu.
rewrite /ud_leaf /ud_ends.
have e : forall i, ud_secret T1 a i = ud_secret T2 a i.
{ move=> i.
  rewrite /ud_secret.
  by rewrite hp. }
have hl : [seq ud_chain_node s (ud_lookup T1) pp a i (ud_digit m i)
    (ud_secret T1 a i) slh_chain_base.-1 | i <- iota 0 slh_chain_count] =
  [seq ud_chain_node s (ud_lookup T2) pp a i (ud_digit m i)
    (ud_secret T2 a i) slh_chain_base.-1 | i <- iota 0 slh_chain_count].
{ apply: eq_map => i.
  apply: ud_chain_node_cong; last exact: e.
  move=> n.
  exact: hu. }
by rewrite hl.
Qed.

Lemma ud_xnode_local (msgf : nat -> bytes 16) l t h p :
  (forall q i, getm T1 (shrincs_slh_wots_prf_address (l, t, q) i) =
    getm T2 (shrincs_slh_wots_prf_address (l, t, q) i)) ->
  (forall q i n, getm T1 (ud_address (l, t, q) i n) =
    getm T2 (ud_address (l, t, q) i n)) ->
  ud_xnode s (ud_lookup T1) T1 pp msgf l t h p =
  ud_xnode s (ud_lookup T2) T2 pp msgf l t h p.
Proof.
move=> hp hu.
elim: h p => [|h ih] p.
- exact: ud_leaf_local (hp p) (hu p).
- cbn [ud_xnode].
  by rewrite !ih.
Qed.

Lemma ud_msg_local l idx :
  below_agree l ->
  ud_msg s (ud_lookup T1) T1 pp l idx = ud_msg s (ud_lookup T2) T2 pp l idx.
Proof.
elim: l idx => [|l ih] idx hb.
- case: hb => _ [_ hf].
  exact: (fors_public_eq pp hf).
- have hb' : below_agree l.
  { case: hb => h1 [h2 h3].
    split; last split; last exact: h3.
    + move=> a i ha.
      apply: h1.
      exact: ltn_trans ha (ltnSn l).
    + move=> a i n ha.
      apply: h2.
      exact: ltn_trans ha (ltnSn l). }
  change (ud_xnode s (ud_lookup T1) T1 pp (ud_msg s (ud_lookup T1) T1 pp l)
      l idx slh_xmss_height 0 =
    ud_xnode s (ud_lookup T2) T2 pp (ud_msg s (ud_lookup T2) T2 pp l)
      l idx slh_xmss_height 0).
  have e : ud_msg s (ud_lookup T1) T1 pp l = ud_msg s (ud_lookup T2) T2 pp l
    by apply: boolp.funext => x; exact: ih.
  rewrite e.
  apply: ud_xnode_local => q i.
  + case: hb => h1 _.
    exact: h1 (l, idx, q) i (ltnSn l).
  + move=> n.
    case: hb => _ [h2 _].
    exact: h2 (l, idx, q) i n (ltnSn l).
Qed.

End Local.
