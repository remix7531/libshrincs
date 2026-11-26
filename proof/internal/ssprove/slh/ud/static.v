(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.static

    Static facts about the query list of a UD leg: every query is a chain
    tweak at position [s], the tweaks are pairwise distinct and their number
    is the number of chains. *)

From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table games wots.classes wots.schedule wots.universe ud.model ud.games
  ud.reduction.

#[local] Open Scope nat_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma ud_chains_in a i :
  (a, i) \in ud_chains -> a \in slh_wots_keys /\ i < slh_chain_count.
Proof.
rewrite /ud_chains => /flatten_mapP [b hb he].
move/mapP: he => [j hj eq].
case: eq => -> ->.
split; first exact: hb.
by move: hj; rewrite mem_iota add0n => /andP [_ h].
Qed.

Lemma ud_chains_uniq : uniq ud_chains.
Proof.
rewrite /ud_chains.
apply: uniq_flatten_map; first exact: slh_wots_keys_uniq.
- move=> a _.
  have inj : injective (fun i : nat => (a, i)) by move=> i j e; case: e.
  rewrite (map_inj_uniq inj).
  exact: iota_uniq.
- move=> a b e ha hb he he'.
  move/mapP: he => [i _ ei].
  move/mapP: he' => [j _ ej].
  rewrite ei in ej.
  by case: ej.
Qed.

Lemma ud_chain_tweak_inj s a i b j :
  s < 256 -> (a, i) \in ud_chains -> (b, j) \in ud_chains ->
  slh_wots_hash_tweak a i s = slh_wots_hash_tweak b j s -> (a, i) = (b, j).
Proof.
move=> hs ha hb he.
have [ha1 ha2] := ud_chains_in _ _ ha.
have [hb1 hb2] := ud_chains_in _ _ hb.
have hc : forall k, k < slh_chain_count -> k < 256.
{ move=> k hk; exact: ltn_trans hk slh_chain_count_lt. }
have [-> -> _] := wots_tweak_inj (slh_wots_keys_wf _ ha1) (slh_wots_keys_wf _ hb1)
  (hc _ ha2) (hc _ hb2) hs hs (he : slh_wots_hash_tweak a i (0 + s) = _).
by [].
Qed.

Lemma ud_queries_uniq s :
  s < 256 -> uniq [seq slh_wots_hash_tweak ai.1 ai.2 s | ai <- ud_chains].
Proof.
move=> hs.
have inj : {in ud_chains &, injective
    (fun ai : shrincs_slh_coord * nat => slh_wots_hash_tweak ai.1 ai.2 s)}.
{ move=> [a i] [b j] ha hb /= he.
  exact: ud_chain_tweak_inj hs ha hb he. }
rewrite (map_inj_in_uniq inj).
exact: ud_chains_uniq.
Qed.

Lemma pmap_id_map_some (T U : Type) (f : T -> U) (l : seq T) :
  pmap id [seq Some (f x) | x <- l] = [seq f x | x <- l].
Proof. by elim: l => [|x l ih] //=; rewrite ih. Qed.

Lemma ud_queries_tweaks s :
  pmap id (ud_queries s) = [seq slh_wots_hash_tweak ai.1 ai.2 s | ai <- ud_chains].
Proof. exact: pmap_id_map_some. Qed.

Lemma ud_class_tweak s a i : slh_wots_position_class s (slh_wots_hash_tweak a i s).
Proof. by rewrite /slh_wots_position_class slh_wots_hash_tweak_class /= eqxx. Qed.

Lemma ud_queries_class s : all (slh_wots_position_class s) (pmap id (ud_queries s)).
Proof.
rewrite ud_queries_tweaks all_map.
apply/allP => ai _.
exact: ud_class_tweak.
Qed.

Lemma count_isSome_queries s : count isSome (ud_queries s) = size ud_chains.
Proof.
rewrite /ud_queries.
elim: ud_chains => [|x l ih] //=.
by rewrite ih.
Qed.

Lemma size_queries s : size (ud_queries s) = size ud_chains.
Proof. by rewrite /ud_queries size_map. Qed.

Lemma ud_queries_uniq_pmap s :
  s < 256 -> uniq ([::] ++ pmap id (ud_queries s)).
Proof.
move=> hs.
rewrite cat0s ud_queries_tweaks.
exact: (ud_queries_uniq s hs).
Qed.

Lemma ud_queries_budget s :
  size ([::] : seq tweak) + count isSome (ud_queries s) <= size ud_chains.
Proof.
rewrite add0n.
rewrite count_isSome_queries.
exact: leqnn.
Qed.
