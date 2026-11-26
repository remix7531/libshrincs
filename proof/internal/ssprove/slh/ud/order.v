(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.order

    The chains of the virtual hypertree are listed layer by layer. *)

From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table games wots.classes wots.schedule ud.model ud.games ud.align0
  ud.addr_facts.

#[local] Open Scope nat_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

(** In a list of blocks indexed by increasing numbers, an element of a block
    precedes every element of a block with a larger number. *)
Lemma index_blocks_lt (T : eqType) (layer : T -> nat) (B : nat -> seq T)
    (hB : forall l x, x \in B l -> layer x = l) (Ls : seq nat) :
  sorted ltn Ls ->
  forall x y, x \in flatten [seq B l | l <- Ls] -> y \in flatten [seq B l | l <- Ls] ->
  layer x < layer y ->
  index x (flatten [seq B l | l <- Ls]) < index y (flatten [seq B l | l <- Ls]).
Proof.
elim: Ls => [|l0 Ls ih] hsort x y hx hy hlt.
- by move: hx; rewrite /= in_nil.
- have hs' : sorted ltn Ls := path_sorted hsort.
  have hmin : all (ltn l0) Ls := order_path_min ltn_trans hsort.
  have hhigh : forall z, z \in flatten [seq B l | l <- Ls] -> l0 < layer z.
  { move=> z /flatten_mapP [l hl hz].
    rewrite (hB _ _ hz).
    exact: (allP hmin l hl). }
  have hnot : forall z, layer z != l0 -> z \notin B l0.
  { move=> z hz.
    apply/negP => hin.
    by rewrite (hB _ _ hin) eqxx in hz. }
  change (index x (B l0 ++ flatten [seq B l | l <- Ls]) <
    index y (B l0 ++ flatten [seq B l | l <- Ls])).
  rewrite !index_cat.
  case hxB: (x \in B l0).
  + have hxl : layer x = l0 := hB _ _ hxB.
    have hyB : y \notin B l0.
    { apply: hnot.
      move: hlt; rewrite hxl => h.
      by rewrite (gtn_eqF h). }
    rewrite (negbTE hyB).
    have h := index_mem x (B l0).
    rewrite hxB in h.
    exact: leq_trans h (leq_addr _ _).
  + have hxL : x \in flatten [seq B l | l <- Ls].
    { move: hx; rewrite /= mem_cat hxB /= => h.
      exact: h. }
    have hyL : y \in flatten [seq B l | l <- Ls].
    { move: hy; rewrite /= mem_cat => /orP [h|h].
      - exfalso.
        have e : layer y = l0 := hB _ _ h.
        have := hhigh x hxL.
        rewrite -e.
        move=> h0.
        have := ltn_trans h0 hlt.
        by rewrite e ltnn.
      - exact: h. }
    have hyB : y \notin B l0.
    { apply: hnot.
      have h := hhigh y hyL.
      by rewrite (gtn_eqF h). }
    rewrite (negbTE hyB) /=.
    rewrite ltn_add2l.
    exact: ih hs' x y hxL hyL hlt.
Qed.

Definition ud_layer (ai : shrincs_slh_coord * nat) : nat := ai.1.1.1.

Lemma ud_chains_blocks :
  ud_chains = flatten [seq flatten [seq [seq (a, i) | i <- iota 0 slh_chain_count]
    | a <- slh_wots_layer_keys l] | l <- iota 0 slh_layer_count].
Proof.
rewrite /ud_chains /slh_wots_keys.
exact: flatten_map_flatten_map.
Qed.

Lemma chains_layer_order x y :
  x \in ud_chains -> y \in ud_chains -> ud_layer x < ud_layer y ->
  index x ud_chains < index y ud_chains.
Proof.
rewrite ud_chains_blocks.
apply: (@index_blocks_lt _ ud_layer
  (fun l => flatten [seq [seq (a, i) | i <- iota 0 slh_chain_count]
    | a <- slh_wots_layer_keys l])).
- move=> l z /flatten_mapP [a ha /mapP [i _ ->]].
  by have [e _ _] := slh_wots_layer_keys_range l a ha.
- exact: iota_ltn_sorted.
Qed.
