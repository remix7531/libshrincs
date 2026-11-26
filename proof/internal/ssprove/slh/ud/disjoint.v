(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.disjoint

    The override addresses carry tag 7 and the key schedule tags 5 and 6, so
    the override blocks are disjoint from the schedule and from one another. *)

From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table games wots.schedule ud.model ud.games.

#[local] Open Scope nat_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Definition ud_tag (a : shrincs_slh_secret_address) : nat := a.1.1.1.2.

Lemma ud_block_tag n a : a \in ud_block n -> ud_tag a = 7.
Proof.
rewrite /ud_block => /mapP [ai _ ->].
reflexivity.
Qed.

Lemma slh_secret_schedule_tag a :
  a \in slh_secret_schedule -> ud_tag a != 7.
Proof.
rewrite /slh_secret_schedule mem_cat => /orP [] /flatten_mapP [l _].
- move=> /flatten_mapP [t _] /flatten_mapP [k _] /mapP [i _ ->].
  reflexivity.
- move=> /flatten_mapP [k _] /mapP [i _ ->].
  reflexivity.
Qed.

Lemma ud_block_pos n a : a \in ud_block n -> a.2 = n.
Proof.
rewrite /ud_block => /mapP [ai _ ->].
reflexivity.
Qed.

Lemma slh_ud_schedule_pos m a : a \in slh_ud_schedule m -> (0 < a.2) && (a.2 <= m).
Proof.
rewrite /slh_ud_schedule => /flatten_mapP [n hn hb].
rewrite (ud_block_pos n a hb).
move: hn; rewrite mem_iota => /andP [h1 h2].
by rewrite h1 -ltnS; move: h2; rewrite add1n.
Qed.

Lemma avoids_cat (T : eqType) (A B C : seq T) (a : T) :
  (a \in A -> a \notin C) -> (a \in B -> a \notin C) -> a \in A ++ B -> a \notin C.
Proof.
move=> hA hB.
rewrite mem_cat => /orP [h | h].
- exact: hA.
- exact: hB.
Qed.

(** The schedule of hybrid [s] and the earlier blocks avoid the block of position [s+1]. *)
Lemma ud_schedule_avoids s (a : shrincs_slh_secret_address) :
  a \in slh_secret_schedule ++ slh_ud_schedule s -> a \notin ud_block s.+1.
Proof.
apply: avoids_cat.
- move=> h.
  apply/negP => hb.
  have h7 := ud_block_tag _ _ hb.
  have h5 := slh_secret_schedule_tag _ h.
  by rewrite h7 eqxx in h5.
- move=> h.
  apply/negP => hb.
  have h1 := slh_ud_schedule_pos _ _ h.
  have h2 := ud_block_pos _ _ hb.
  move/andP: h1 => [_ h1].
  rewrite h2 in h1.
  by rewrite ltnn in h1.
Qed.

Lemma ud_schedule_in_block m x :
  x \in slh_ud_schedule m -> exists n, x \in ud_block n.
Proof.
rewrite /slh_ud_schedule => /flatten_mapP [n _ hb].
by exists n.
Qed.
