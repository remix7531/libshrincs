(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.addr_facts

    Membership of the secret and override addresses of one chain in the
    previous-position block and in the next block. *)

From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table games wots.classes wots.schedule ud.model ud.games ud.disjoint ud.align.

#[local] Open Scope nat_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".
Local Opaque ud_chains slh_secret_schedule slh_ud_schedule slh_wots_keys.

Lemma prf_address_inj a i a' i' :
  shrincs_slh_wots_prf_address a i = shrincs_slh_wots_prf_address a' i' ->
  a = a' /\ i = i'.
Proof.
rewrite /shrincs_slh_wots_prf_address => e.
have := shrincs_slh_address_of_inj _ _ _ _ _ _ _ _ e.
by move=> [-> [_ [-> _]]].
Qed.

Lemma ud_address_inj a i n a' i' n' :
  ud_address a i n = ud_address a' i' n' -> a = a' /\ i = i' /\ n = n'.
Proof.
rewrite /ud_address => e.
have := shrincs_slh_address_of_inj _ _ _ _ _ _ _ _ e.
by move=> [-> [_ [-> ->]]].
Qed.

Lemma prf_in_pblk s a i :
  (shrincs_slh_wots_prf_address a i \in ud_pblk s) =
  (s == 0) && ((a, i) \in ud_chains).
Proof.
apply/idP/idP.
- move/mapP => [[b j] hb e].
  rewrite /ud_prev_addr /= in e.
  case hs0: (s == 0).
  + rewrite hs0 in e.
    have [hab hij] := prf_address_inj _ _ _ _ e.
    by rewrite hab hij hb.
  + rewrite hs0 in e.
    have := congr1 ud_tag e.
    by rewrite /ud_tag /ud_address /shrincs_slh_wots_prf_address
      /shrincs_slh_address_of /=.
- move=> /andP [h0 hin].
  apply/mapP; exists (a, i) => //.
  by rewrite /ud_prev_addr /= h0.
Qed.

Lemma ud_in_pblk s a i n :
  (ud_address a i n \in ud_pblk s) =
  (s != 0) && (n == s) && ((a, i) \in ud_chains).
Proof.
apply/idP/idP.
- move/mapP => [[b j] hb e].
  rewrite /ud_prev_addr /= in e.
  case hs0: (s == 0).
  + rewrite hs0 in e.
    have := congr1 ud_tag e.
    by rewrite /ud_tag /ud_address /shrincs_slh_wots_prf_address
      /shrincs_slh_address_of /=.
  + rewrite hs0 in e.
    have [hab [hij hns]] := ud_address_inj _ _ _ _ _ _ e.
    by rewrite hab hij hns hb eqxx.
- move=> /andP [/andP [h0 hn] hin].
  apply/mapP; exists (a, i) => //.
  rewrite /ud_prev_addr /=.
  move: h0; case hs0: (s == 0) => //= _.
  by rewrite (eqP hn).
Qed.

Lemma ud_in_block s a i n :
  (ud_address a i n \in ud_block s) = (n == s) && ((a, i) \in ud_chains).
Proof.
apply/idP/idP.
- move/mapP => [[b j] hb e].
  have [hab [hij hns]] := ud_address_inj _ _ _ _ _ _ e.
  by rewrite hab hij hns hb eqxx.
- move=> /andP [hn hin].
  apply/mapP; exists (a, i) => //.
  by rewrite /= (eqP hn).
Qed.

Lemma prf_notin_block s a i : shrincs_slh_wots_prf_address a i \notin ud_block s.
Proof.
apply/negP => /mapP [[b j] hb e].
have := congr1 ud_tag e.
by rewrite /ud_tag /ud_address /shrincs_slh_wots_prf_address
  /shrincs_slh_address_of /=.
Qed.
