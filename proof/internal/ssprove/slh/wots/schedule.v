(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.wots.schedule

    The virtual hypertree contains one WOTS-TW key per leaf of every XMSS
    tree of every layer. The lists below are symbolic: their sizes are proved
    from the construction and never evaluated. The chain-step targets do not
    depend on the signed digits, so they can be committed before the public
    seed. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params wots.classes.

#[local] Open Scope nat_scope.

Definition slh_layer_trees (layer : nat) : nat :=
  2 ^ (slh_xmss_height * (slh_layer_count - layer - 1)).

Definition slh_wots_layer_keys (layer : nat) : seq shrincs_slh_coord :=
  [seq (layer, t, k) | t <- iota 0 (slh_layer_trees layer),
    k <- iota 0 (2 ^ slh_xmss_height)].

Definition slh_wots_keys : seq shrincs_slh_coord :=
  flatten [seq slh_wots_layer_keys layer | layer <- iota 0 slh_layer_count].

(** A chain applies fifteen hash steps. *)
Definition slh_wots_steps : seq (nat * nat) :=
  [seq (i, j) | i <- iota 0 slh_chain_count, j <- iota 0 slh_chain_base.-1].

Definition slh_wots_targets : seq tweak :=
  flatten [seq [seq slh_wots_hash_tweak a ij.1 ij.2 | ij <- slh_wots_steps]
    | a <- slh_wots_keys].

Lemma slh_wots_steps_size : size slh_wots_steps = slh_chain_count * 15.
Proof. by rewrite /slh_wots_steps size_allpairs !size_iota. Qed.

Lemma slh_wots_layer_keys_size layer :
  size (slh_wots_layer_keys layer) = slh_layer_trees layer * 2 ^ slh_xmss_height.
Proof. by rewrite /slh_wots_layer_keys size_allpairs !size_iota. Qed.

(** Layer sizes, kept folded: [2^(9*(4-l)) * 2^9 = 2^(9*(5-l))]. *)
Lemma slh_wots_layer_keys_pow layer :
  layer < slh_layer_count ->
  size (slh_wots_layer_keys layer) = 2 ^ (slh_xmss_height * (slh_layer_count - layer)).
Proof.
move=> hl.
rewrite slh_wots_layer_keys_size /slh_layer_trees -expnD.
congr (2 ^ _).
move: hl; rewrite /slh_layer_count /slh_xmss_height.
by case: layer => [|[|[|[|[|]]]]].
Qed.

#[local] Arguments expn : simpl never.

Lemma add5 a b c d e : a + (b + (c + (d + e))) = a + b + c + d + e.
Proof. by rewrite !addnA. Qed.

Lemma sumn_map5 (f : nat -> nat) :
  sumn (map f [:: 0; 1; 2; 3; 4]) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))).
Proof. by []. Qed.

Lemma slh_wots_keys_size : size slh_wots_keys = slh_wots_count.
Proof.
rewrite /slh_wots_keys size_flatten.
rewrite /shape -(map_comp size slh_wots_layer_keys).
have -> : map (size \o slh_wots_layer_keys) (iota 0 slh_layer_count) =
    map (fun l => 2 ^ (slh_xmss_height * (slh_layer_count - l)))
      (iota 0 slh_layer_count).
{ apply/eq_in_map => l; rewrite mem_iota add0n => /andP [_ hl].
  exact: slh_wots_layer_keys_pow. }
rewrite /slh_wots_count /slh_layer_count.
have e0 : iota 0 5 = [:: 0; 1; 2; 3; 4] := erefl.
have h0 : slh_xmss_height * (5 - 0) = 45 := erefl.
have h1 : slh_xmss_height * (5 - 1) = 36 := erefl.
have h2 : slh_xmss_height * (5 - 2) = 27 := erefl.
have h3 : slh_xmss_height * (5 - 3) = 18 := erefl.
have h4 : slh_xmss_height * (5 - 4) = 9 := erefl.
rewrite e0 sumn_map5; cbv beta.
rewrite h0 h1 h2 h3 h4 addn0.
exact: add5.
Qed.

Lemma uniq_flatten_map {A B : eqType} (f : A -> seq B) (s : seq A) :
  uniq s -> (forall x, x \in s -> uniq (f x)) ->
  (forall x y e, x \in s -> y \in s -> e \in f x -> e \in f y -> x = y) ->
  uniq (flatten (map f s)).
Proof.
elim: s => [|x s ih] //= /andP [hx hs] hf hd.
rewrite cat_uniq hf ?inE ?eqxx //=.
apply/andP; split.
- apply/hasPn => e he.
  apply/negP => hes.
  have [l hl hey] := flattenP he.
  move/mapP: hl => [y hy hly].
  rewrite hly in hey.
  have hyy : y \in x :: s by rewrite inE hy orbT.
  have exy := hd x y e (mem_head _ _) hyy hes hey.
  by rewrite exy hy in hx.
- apply: ih => //.
  + move=> z hz.
    apply: hf.
    by rewrite inE hz orbT.
  + move=> y z0 e hy hz0 ey ez.
    have hy' : y \in x :: s by rewrite inE hy orbT.
    have hz' : z0 \in x :: s by rewrite inE hz0 orbT.
    exact: hd y z0 e hy' hz' ey ez.
Qed.

Lemma slh_wots_layer_keys_uniq layer : uniq (slh_wots_layer_keys layer).
Proof.
rewrite /slh_wots_layer_keys.
apply: allpairs_uniq; [exact: iota_uniq | exact: iota_uniq |].
by apply: in2W => -[t k] [t' k'] /= [-> ->].
Qed.

Lemma slh_wots_layer_keys_in layer t k :
  t < slh_layer_trees layer -> k < 2 ^ slh_xmss_height ->
  (layer, t, k) \in slh_wots_layer_keys layer.
Proof.
move=> ht hk.
apply/allpairsP; exists (t, k).
split.
- by rewrite mem_iota add0n leq0n ht.
- by rewrite mem_iota add0n leq0n hk.
- by [].
Qed.

Lemma slh_wots_layer_keys_range layer e :
  e \in slh_wots_layer_keys layer ->
  [/\ e.1.1 = layer, e.1.2 < slh_layer_trees layer & e.2 < 2 ^ slh_xmss_height].
Proof.
move/allpairsP => [[t k] [ht hk he]].
rewrite he.
move: ht hk; rewrite !mem_iota !add0n !leq0n !andTb => ht hk.
by split.
Qed.

Lemma slh_wots_keys_uniq : uniq slh_wots_keys.
Proof.
rewrite /slh_wots_keys.
apply: uniq_flatten_map; first exact: iota_uniq.
- by move=> l _; exact: slh_wots_layer_keys_uniq.
- move=> x y e _ _ hx hy.
  have [h1 _ _] := slh_wots_layer_keys_range x e hx.
  have [h2 _ _] := slh_wots_layer_keys_range y e hy.
  by rewrite -h1 -h2.
Qed.

Lemma slh_wots_keys_in layer t k :
  layer < slh_layer_count -> t < slh_layer_trees layer ->
  k < 2 ^ slh_xmss_height ->
  (layer, t, k) \in slh_wots_keys.
Proof.
move=> hl ht hk.
apply/flattenP; exists (slh_wots_layer_keys layer).
- apply/mapP; exists layer.
  + by rewrite mem_iota add0n leq0n hl.
  + by [].
- exact: slh_wots_layer_keys_in.
Qed.

Lemma slh_wots_keys_range e :
  e \in slh_wots_keys ->
  [/\ e.1.1 < slh_layer_count, e.1.2 < slh_layer_trees e.1.1 &
      e.2 < 2 ^ slh_xmss_height].
Proof.
rewrite /slh_wots_keys => /flatten_mapP [layer hlayer hel].
have [h1 h2 h3] := slh_wots_layer_keys_range layer e hel.
have h4 : layer < slh_layer_count.
{ move: hlayer; rewrite mem_iota add0n => /andP [_ h].
  exact: h. }
rewrite h1.
exact: And3 h4 h2 h3.
Qed.
