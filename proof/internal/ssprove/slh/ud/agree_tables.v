(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.agree_tables

    Chain agreement of consecutive hybrids from the lookups of the two key
    tables: the tables agree outside the previous-position and the next block,
    the previous-position entries agree at the chains below the leg, and at
    the chains above it the next block holds the hash of the previous entry. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  model.merkle model.xmss model.fors model.hypertree bridge.table games
  ud.model ud.games ud.correct ud.agree ud.disjoint ud.align ud.addr_facts
  wots.schedule.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".
Local Opaque ud_chains slh_secret_schedule slh_ud_schedule slh_wots_keys.

Lemma chain_one pp (a : shrincs_slh_coord) i x s0 :
  s0 < slh_chain_base ->
  shrincs_slh_chain shrincs_slh_table pp a i x s0 1 =
  shrincs_slh_sha256_hash pp (shrincs_slh_wots_hash_address a i s0) [:: x].
Proof.
move=> h.
rewrite /shrincs_slh_chain /=.
rewrite FcE //.
Qed.

Section AgreeTables.
Context (s : nat) (pp : bytes 16) (kG kR : shrincs_slh_secret_table).
Context (hs : s < slh_chain_base.-1).
Context (E Z X : shrincs_slh_coord * nat -> bytes 16).
Context (hT1 : forall x, x \notin ud_pblk s -> x \notin ud_block s.+1 ->
  getm kR x = getm kG x).
Context (hG : forall ai, ai \in ud_chains ->
  getm kG (ud_prev_addr s ai) = Some (E ai)).
Context (hR : forall ai, ai \in ud_chains ->
  getm kR (ud_prev_addr s ai) = Some (Z ai)).
Context (hY : forall ai, ai \in ud_chains ->
  getm kR (ud_address ai.1 ai.2 s.+1) =
  Some (shrincs_slh_sha256_hash pp
    (shrincs_slh_wots_hash_address ai.1 ai.2 s) [:: X ai])).
Context (hU : forall a i n, (a, i) \notin ud_chains ->
  getm kG (ud_address a i n) = None).
Context (hUp : forall a i, (a, i) \notin ud_chains ->
  getm kG (shrincs_slh_wots_prf_address a i) = None).

Lemma chain_agree_tables a i d :
  ((a, i) \in ud_chains -> (s < d -> E (a, i) = X (a, i)) /\
    (d <= s -> E (a, i) = Z (a, i))) ->
  chain_agree s pp (ud_lookup kG) (ud_lookup kR) a i d
    (ud_secret kG a i) (ud_secret kR a i).
Proof.
move=> hsel.
rewrite /chain_agree.
case hd: (d <= s).
- have e1 : minn s d = d := minn_r hd.
  have e2 : minn s.+1 d = d := minn_r (leq_trans hd (leqnSn s)).
  rewrite /ud_chain_root e1 e2.
  have hx : ud_secret kG a i = ud_secret kR a i.
  { rewrite /ud_secret.
    case hp: (shrincs_slh_wots_prf_address a i \in ud_pblk s).
    - move: hp; rewrite prf_in_pblk => /andP [h0 hin].
      have ep : ud_prev_addr s (a, i) = shrincs_slh_wots_prf_address a i.
      { by rewrite /ud_prev_addr h0. }
      have hgE : getm kG (shrincs_slh_wots_prf_address a i) = Some (E (a, i)).
      { rewrite -ep.
        exact: hG hin. }
      have hrZ : getm kR (shrincs_slh_wots_prf_address a i) = Some (Z (a, i)).
      { rewrite -ep.
        exact: hR hin. }
      rewrite hgE hrZ /=.
      exact: proj2 (hsel hin) hd.
    - have hn1 : shrincs_slh_wots_prf_address a i \notin ud_pblk s.
      { by rewrite hp. }
      have hn2 := prf_notin_block s.+1 a i.
      by rewrite (hT1 hn1 hn2). }
  rewrite hx.
  case hd0: (d == 0) => //.
  rewrite /ud_lookup.
  have hyeq : getm kG (ud_address a i d) = getm kR (ud_address a i d).
  { case hp: (ud_address a i d \in ud_pblk s).
    - move: hp; rewrite ud_in_pblk => /andP [/andP [hs0 hds] hin].
      have hdd : d = s := eqP hds.
      have ep : ud_prev_addr s (a, i) = ud_address a i d.
      { by rewrite /ud_prev_addr (negbTE hs0) hdd. }
      rewrite -ep (hG hin) (hR hin).
      by rewrite (proj2 (hsel hin) hd).
    - have hn1 : ud_address a i d \notin ud_pblk s.
      { by rewrite hp. }
      have hn2 : ud_address a i d \notin ud_block s.+1.
      { rewrite ud_in_block.
        apply/negP => /andP [h _].
        move: hd; rewrite (eqP h).
        by rewrite ltnn. }
      by rewrite (hT1 hn1 hn2). }
  by rewrite hyeq.
- have hsd : s < d by rewrite ltnNge hd.
  have e1 : minn s d = s := minn_l (ltnW hsd).
  have e2 : minn s.+1 d = s.+1 := minn_l hsd.
  rewrite /ud_chain_root e1 e2.
  have hne : (s.+1 == 0) = false := erefl.
  rewrite hne.
  have hsb : s < slh_chain_base := leq_trans hs (leq_pred _).
  case hin: ((a, i) \in ud_chains).
  + have hX : E (a, i) = X (a, i) := proj1 (hsel hin) hsd.
    have hyr : getm kR (ud_address a i s.+1) =
      Some (shrincs_slh_sha256_hash pp
        (shrincs_slh_wots_hash_address a i s) [:: X (a, i)]) := hY hin.
    rewrite /ud_lookup hyr.
    case hs0: (s == 0).
    { have ep : ud_prev_addr s (a, i) = shrincs_slh_wots_prf_address a i.
      { by rewrite /ud_prev_addr hs0. }
      have hgE : getm kG (shrincs_slh_wots_prf_address a i) = Some (E (a, i)).
      { rewrite -ep.
        exact: hG hin. }
      rewrite /ud_secret hgE /=.
      rewrite hX FcE; first exact: hsb.
      reflexivity. }
    { have ep : ud_prev_addr s (a, i) = ud_address a i s.
      { by rewrite /ud_prev_addr hs0. }
      have hgE : getm kG (ud_address a i s) = Some (E (a, i)).
      { rewrite -ep.
        exact: hG hin. }
      rewrite hgE /=.
      rewrite hX FcE; first exact: hsb.
      reflexivity. }
  + have hnin : (a, i) \notin ud_chains by rewrite hin.
    have hy : getm kR (ud_address a i s.+1) = None.
    { have hn1 : ud_address a i s.+1 \notin ud_pblk s.
      { by rewrite ud_in_pblk hin andbF. }
      have hn2 : ud_address a i s.+1 \notin ud_block s.+1.
      { by rewrite ud_in_block hin andbF. }
      by rewrite (hT1 hn1 hn2) (hU s.+1 hnin). }
    have hx : ud_secret kR a i = ud_secret kG a i.
    { have hn1 : shrincs_slh_wots_prf_address a i \notin ud_pblk s.
      { by rewrite prf_in_pblk hin andbF. }
      have hn2 := prf_notin_block s.+1 a i.
      by rewrite /ud_secret (hT1 hn1 hn2). }
    rewrite /ud_lookup hy.
    case hs0: (s == 0).
    * by rewrite hx (eqP hs0).
    * rewrite (hU s hnin).
      rewrite hx.
      rewrite /shrincs_slh_chain.
      have hc := chainc_cat (slh_PP shrincs_slh_table) (slh_N shrincs_slh_table)
        slh_chain_base
        (fun pp i j x => slh_hash shrincs_slh_table pp
          (shrincs_slh_wots_hash_address a i j) [:: x]) pp i (ud_secret kG a i) 0 s 1.
      rewrite addn1 in hc.
      exact: hc.
Qed.

Lemma all_agree_tables :
  (forall ai, ai \in ud_chains ->
    let a := ai.1 in
    let d := ud_digit (ud_msg s (ud_lookup kG) kG pp a.1.1
      (addn (muln a.1.2 (expn 2 slh_xmss_height)) a.2)) ai.2 in
    (s < d -> E ai = X ai) /\ (d <= s -> E ai = Z ai)) ->
  all_agree s pp (ud_lookup kG) (ud_lookup kR) kG kR.
Proof.
move=> hsel l t q i hi.
apply: chain_agree_tables => hin.
exact: hsel ((l, t, q), i) hin.
Qed.

End AgreeTables.
