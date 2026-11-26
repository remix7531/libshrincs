(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.tree_fresh

    Freshness of the targets of the union tree-class hop: distinct inner
    nodes of the XMSS and FORS trees have distinct tweaks, and the tweaks of
    the two families differ in their type. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape hash.
From Shrincs.internal.ssprove.slh Require Import params model.address games
  fors.classes wots.classes wots.schedule wots.universe fors.nodes
  fors.xmss_universe fors.tree_hop fors.leaf_hop fors.universe.
From Stdlib Require Import BinInt Lia.
From mathcomp Require Import word_ssrZ word.
From Shrincs.internal.ssprove.slh.sampling Require Import kprog tcr_service th_form.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

#[local] Open Scope nat_scope.

Lemma slh_xmss_tweak_inj l t h p l' t' h' p' :
  (Z.of_nat l < wbase U8)%Z -> (Z.of_nat t < wbase U64)%Z ->
  (Z.of_nat h < wbase U32)%Z -> (Z.of_nat p < wbase U32)%Z ->
  (Z.of_nat l' < wbase U8)%Z -> (Z.of_nat t' < wbase U64)%Z ->
  (Z.of_nat h' < wbase U32)%Z -> (Z.of_nat p' < wbase U32)%Z ->
  slh_xmss_tweak (l, t, 0) h p = slh_xmss_tweak (l', t', 0) h' p' ->
  [/\ l = l', t = t', h = h' & p = p'].
Proof.
move=> hl ht hh hp hl' ht' hh' hp' he.
rewrite /slh_xmss_tweak /tweak_of /= in he.
have el := congr1 (fun x : tweak => x.1.1.1.1.1) he.
have et := congr1 (fun x : tweak => x.1.1.1.1.2) he.
have eh := congr1 (fun x : tweak => x.1.2) he.
have ep := congr1 (fun x : tweak => x.2) he.
have := slh_uint_inj U8 _ _ hl hl' el.
have := slh_uint_inj U64 _ _ ht ht' et.
have := slh_uint_inj U32 _ _ hh hh' eh.
have := slh_uint_inj U32 _ _ hp hp' ep.
by move=> -> -> -> ->.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The trees of the layers *)

Lemma slh_xmss_trees_range lt :
  lt \in slh_xmss_trees ->
  lt.1 < slh_layer_count /\ lt.2 < slh_layer_trees lt.1.
Proof.
rewrite /slh_xmss_trees => /flatten_mapP [l hl /mapP [t ht ->]].
move: hl ht; rewrite !mem_iota !add0n => /andP [_ hl] /andP [_ ht].
by split.
Qed.

Lemma slh_xmss_trees_uniq : uniq slh_xmss_trees.
Proof.
rewrite /slh_xmss_trees.
apply: uniq_flatten_map; first exact: iota_uniq.
- move=> l _.
  rewrite map_inj_uniq; last exact: iota_uniq.
  by move=> t t' [].
- move=> x y e _ _ hx hy.
  move: hx hy => /mapP [t _ ->] /mapP [t' _ [<- _]].
  by [].
Qed.

(* ------------------------------------------------------------------ *)
(** ** The XMSS inner nodes *)

Local Opaque slh_node_ids slh_xmss_trees.

Definition slh_xmss_call_tweak (lt hp : nat * nat) : tweak :=
  slh_xmss_tweak (lt.1, lt.2, 0) hp.1 hp.2.

Lemma slh_xmss_inner_call_tweak pp keys lt hp :
  (slh_xmss_inner_call pp keys (lt.1, lt.2, 0) hp).1 = slh_xmss_call_tweak lt hp.
Proof. by []. Qed.

Lemma slh_unzip1_flatten (l : seq (seq tcr_call)) :
  unzip1 (flatten l) = flatten [seq unzip1 x | x <- l].
Proof.
elim: l => [|x l ih] //=.
rewrite /unzip1 map_cat.
rewrite /unzip1 in ih.
by rewrite ih.
Qed.

Lemma slh_xmss_call_wf lt hp :
  lt \in slh_xmss_trees -> hp \in slh_node_ids slh_xmss_height 0 ->
  [/\ (Z.of_nat lt.1 < wbase U8)%Z, (Z.of_nat lt.2 < wbase U64)%Z,
      (Z.of_nat hp.1 < wbase U32)%Z & (Z.of_nat hp.2 < wbase U32)%Z].
Proof.
move=> hlt hhp.
have [h1 h2] := slh_xmss_trees_range _ hlt.
case: hp hhp => h p; rewrite slh_node_ids_mem => /andP [/andP [h0 hh] hp].
have hp' : p < 2 ^ (slh_xmss_height - h).
{ have hq : p %/ 2 ^ (slh_xmss_height - h) < 1 by rewrite (eqP hp).
  by move: hq; rewrite ltn_divLR ?expn_gt0 // mul1n. }
split.
- apply: (wf_range U8 slh_layer_count _ _ h1).
  by apply/Z.leb_le.
- apply: (wf_range U64 (2 ^ 36) _ _ (leq_trans h2 (slh_layer_trees_le _))).
  rewrite Z_of_nat_expn2.
  by apply/Z.leb_le.
- apply: (wf_range U32 (slh_xmss_height.+1) _ _ _).
  + by apply/Z.leb_le.
  + by rewrite ltnS.
- have hle : (Z.of_nat (2 ^ slh_xmss_height) <= wbase U32)%Z.
  { rewrite Z_of_nat_expn2.
    by apply/Z.leb_le. }
  exact: (wf_range U32 (2 ^ slh_xmss_height) p hle
    (leq_trans hp' (leq_pexp2l (isT : 0 < 2) (leq_subr _ _)))).
Qed.

Lemma slh_xmss_forest_inner_fresh pp keys :
  uniq (unzip1 (slh_xmss_forest_inner pp keys)).
Proof.
rewrite /slh_xmss_forest_inner slh_unzip1_flatten -map_comp.
have e : [seq (unzip1 \o (fun lt => [seq slh_xmss_inner_call pp keys
      (lt.1, lt.2, 0) hp | hp <- slh_node_ids slh_xmss_height 0])) lt
    | lt <- slh_xmss_trees] =
  [seq [seq slh_xmss_call_tweak lt hp | hp <- slh_node_ids slh_xmss_height 0]
    | lt <- slh_xmss_trees].
{ apply: eq_map => lt /=.
  by rewrite /unzip1 -map_comp. }
rewrite e.
apply: uniq_flatten_map; first exact: slh_xmss_trees_uniq.
- move=> lt hlt.
  rewrite map_inj_in_uniq; last exact: slh_node_ids_uniq.
  move=> [h p] [h' p'] hh hh' he.
  have [a1 a2 a3 a4] := slh_xmss_call_wf _ _ hlt hh.
  have [b1 b2 b3 b4] := slh_xmss_call_wf _ _ hlt hh'.
  have := slh_xmss_tweak_inj _ _ _ _ _ _ _ _ a1 a2 a3 a4 b1 b2 b3 b4 he.
  move=> [_ _ e1 e2].
  have -> : h = h' := e1.
  have -> : p = p' := e2.
  by [].
- move=> lt lt' tw hlt hlt' h1 h2.
  move: h1 h2 => /mapP [hp hhp ->] /mapP [hp' hhp' he].
  have [a1 a2 a3 a4] := slh_xmss_call_wf _ _ hlt hhp.
  have [b1 b2 b3 b4] := slh_xmss_call_wf _ _ hlt' hhp'.
  have := slh_xmss_tweak_inj _ _ _ _ _ _ _ _ a1 a2 a3 a4 b1 b2 b3 b4 he.
  case: lt lt' {hlt hlt' a1 a2 a3 a4 b1 b2 b3 b4 he} => [l t] [l' t'] /=.
  by move=> [-> -> _ _].
Qed.

(* ------------------------------------------------------------------ *)
(** ** The FORS inner nodes *)

Local Opaque slh_fors_instance_count.

Definition slh_fors_call_tweak (n : nat) (hp : nat * nat) : tweak :=
  slh_fors_tweak (slh_fors_inst n) hp.1 hp.2.

Lemma slh_fors_inner_call_tweak pp keys n hp :
  (slh_fors_inner_call pp keys (slh_fors_inst n) hp).1 =
  slh_fors_call_tweak n hp.
Proof. by []. Qed.

Lemma slh_fors_call_wf n j hp :
  n < slh_fors_instance_count -> j < slh_fors_count ->
  hp \in slh_node_ids slh_fors_height j ->
  [/\ slh_coord_wf (slh_fors_inst n), (Z.of_nat hp.1 < wbase U32)%Z &
      (Z.of_nat hp.2 < wbase U32)%Z].
Proof.
move=> hn hj.
case: hp => h p.
rewrite slh_node_ids_mem => /andP [/andP [h0 hh] hp].
split; first exact: slh_fors_inst_wf.
- apply: (wf_range U32 (slh_fors_height.+1) _ _ _).
  + by apply/Z.leb_le.
  + by rewrite ltnS.
- have hq : p < slh_fors_span.
  { have h1 : p %/ 2 ^ (slh_fors_height - h) < j.+1 by rewrite (eqP hp).
    move: h1; rewrite ltn_divLR ?expn_gt0 // => h2.
    apply: leq_trans h2 _.
    rewrite /slh_fors_span.
    apply: leq_mul hj _.
    exact: leq_pexp2l (isT : 0 < 2) (leq_subr _ _). }
  exact: slh_fors_span_wf _ hq.
Qed.

Lemma slh_fors_inst_inner_mem pp keys a e :
  e \in unzip1 (slh_fors_inst_inner pp keys a) ->
  exists j hp, [/\ j < slh_fors_count, hp \in slh_node_ids slh_fors_height j &
    e = slh_fors_tweak a hp.1 hp.2].
Proof.
rewrite /slh_fors_inst_inner slh_unzip1_flatten.
move/flatten_mapP => [l /mapP [j hj ->] he].
move: he => /mapP [c /mapP [hp hhp ->] ->].
exists j, hp; split => //.
by move: hj; rewrite mem_iota add0n => /andP [_ hj].
Qed.

Lemma slh_fors_inst_inner_fresh pp keys n :
  n < slh_fors_instance_count ->
  uniq (unzip1 (slh_fors_inst_inner pp keys (slh_fors_inst n))).
Proof.
move=> hn.
rewrite /slh_fors_inst_inner slh_unzip1_flatten -map_comp.
have e : [seq (unzip1 \o (fun j => [seq slh_fors_inner_call pp keys
      (slh_fors_inst n) hp | hp <- slh_node_ids slh_fors_height j])) j
    | j <- iota 0 slh_fors_count] =
  [seq [seq slh_fors_call_tweak n hp | hp <- slh_node_ids slh_fors_height j]
    | j <- iota 0 slh_fors_count].
{ apply: eq_map => j /=.
  by rewrite /unzip1 -map_comp. }
rewrite e.
apply: uniq_flatten_map; first exact: iota_uniq.
- move=> j hj.
  have hj' : j < slh_fors_count by move: hj; rewrite mem_iota add0n => /andP [_ h].
  rewrite map_inj_in_uniq; last exact: slh_node_ids_uniq.
  move=> [h p] [h' p'] hh hh' he.
  have [a1 a2 a3] := slh_fors_call_wf _ _ _ hn hj' hh.
  have [b1 b2 b3] := slh_fors_call_wf _ _ _ hn hj' hh'.
  have := slh_fors_tweak_inj _ _ _ _ _ _ a1.1 a1.2.1 a1.2.2 b1.1 b1.2.1 b1.2.2 a2 b2 a3 b3 he.
  move=> hhh.
  have e1 : h = h' := congr1 (fun x => x.1.2) hhh.
  have e2 : p = p' := congr1 (fun x => x.2) hhh.
  by rewrite e1 e2.
- move=> j j' tw hj hj' h1 h2.
  move: h1 h2 => /mapP [hp hhp ->] /mapP [hp' hhp' he].
  have hj1 : j < slh_fors_count by move: hj; rewrite mem_iota add0n => /andP [_ h].
  have hj2 : j' < slh_fors_count by move: hj'; rewrite mem_iota add0n => /andP [_ h].
  have [a1 a2 a3] := slh_fors_call_wf _ _ _ hn hj1 hhp.
  have [b1 b2 b3] := slh_fors_call_wf _ _ _ hn hj2 hhp'.
  have := slh_fors_tweak_inj _ _ _ _ _ _ a1.1 a1.2.1 a1.2.2 b1.1 b1.2.1 b1.2.2 a2 b2 a3 b3 he.
  move=> hhh.
  have e1 : hp.1 = hp'.1 := congr1 (fun x => x.1.2) hhh.
  have e2 : hp.2 = hp'.2 := congr1 (fun x => x.2) hhh.
  clear he hhh a1 a2 a3 b1 b2 b3.
  move: hhp hhp' e1 e2.
  case: hp => h p; case: hp' => h' p' /= hhp hhp' e1 e2.
  move: hhp hhp'.
  rewrite !slh_node_ids_mem => /andP [_ /eqP r1] /andP [_ /eqP r2].
  by rewrite -r1 -r2 -e1 -e2.
Qed.

Lemma slh_fors_forest_targets_fresh pp keys :
  uniq (unzip1 (slh_fors_forest_targets pp keys)).
Proof.
rewrite /slh_fors_forest_targets slh_unzip1_flatten -map_comp.
have e : [seq (unzip1 \o (fun n => slh_fors_inst_inner pp keys (slh_fors_inst n))) n
    | n <- iota 0 slh_fors_instance_count] =
  [seq unzip1 (slh_fors_inst_inner pp keys (slh_fors_inst n))
    | n <- iota 0 slh_fors_instance_count].
{ by apply: eq_map. }
rewrite e.
apply: uniq_flatten_map; first exact: iota_uniq.
- move=> n hn.
  apply: slh_fors_inst_inner_fresh.
  by move: hn; rewrite mem_iota add0n => /andP [_ h].
- move=> n n' tw hn hn' h1 h2.
  have hn1 : n < slh_fors_instance_count
    by move: hn; rewrite mem_iota add0n => /andP [_ h].
  have hn2 : n' < slh_fors_instance_count
    by move: hn'; rewrite mem_iota add0n => /andP [_ h].
  have [j [hp [hj hhp e1]]] := slh_fors_inst_inner_mem _ _ _ _ h1.
  have [j' [hp' [hj' hhp' e2]]] := slh_fors_inst_inner_mem _ _ _ _ h2.
  have [a1 a2 a3] := slh_fors_call_wf _ _ _ hn1 hj hhp.
  have [b1 b2 b3] := slh_fors_call_wf _ _ _ hn2 hj' hhp'.
  have he : slh_fors_tweak (slh_fors_inst n) hp.1 hp.2 =
    slh_fors_tweak (slh_fors_inst n') hp'.1 hp'.2 by rewrite -e1 -e2.
  have hh := slh_fors_tweak_inj _ _ _ _ _ _ a1.1 a1.2.1 a1.2.2 b1.1 b1.2.1
    b1.2.2 a2 b2 a3 b3 he.
  have hi : slh_fors_inst n = slh_fors_inst n' := congr1 (fun x => x.1.1) hh.
  exact: slh_fors_inst_inj _ _ hi.
Qed.

Lemma slh_xmss_inner_mem pp keys e :
  e \in unzip1 (slh_xmss_forest_inner pp keys) ->
  exists lt hp, e = slh_xmss_call_tweak lt hp.
Proof.
rewrite /slh_xmss_forest_inner slh_unzip1_flatten.
move/flatten_mapP => [l /mapP [lt hlt ->] he].
move: he => /mapP [c /mapP [hp hhp ->] ->].
by exists lt, hp.
Qed.

Lemma slh_fors_forest_targets_mem pp keys e :
  e \in unzip1 (slh_fors_forest_targets pp keys) ->
  exists n hp, e = slh_fors_tweak (slh_fors_inst n) hp.1 hp.2.
Proof.
rewrite /slh_fors_forest_targets slh_unzip1_flatten.
move/flatten_mapP => [l /mapP [n hn ->] he].
have [j [hp [hj hhp ee]]] := slh_fors_inst_inner_mem _ _ _ _ he.
by exists n, hp.
Qed.

Lemma slh_xmss_fors_tweak_ne lt hp n hp' :
  slh_xmss_call_tweak lt hp <> slh_fors_tweak (slh_fors_inst n) hp'.1 hp'.2.
Proof.
move=> he.
have t := congr1 (fun x : tweak => x.1.1.1.2) he.
by move: t; rewrite /slh_xmss_call_tweak /slh_xmss_tweak /slh_fors_tweak /tweak_of /=.
Qed.

Lemma slh_tree_targets_fresh pp keys :
  uniq (unzip1 (slh_xmss_forest_inner pp keys ++
                slh_fors_forest_targets pp keys)).
Proof.
rewrite /unzip1 map_cat cat_uniq.
apply/and3P; split.
- exact: slh_xmss_forest_inner_fresh.
- apply/hasPn => e he.
  apply/negP => hx.
  have [lt [hp ex]] := slh_xmss_inner_mem _ _ _ hx.
  have [n [hp' ef]] := slh_fors_forest_targets_mem _ _ _ he.
  apply: (slh_xmss_fors_tweak_ne lt hp n hp').
  by rewrite -ex -ef.
- exact: slh_fors_forest_targets_fresh.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The budget *)

Lemma slh_node_ids_size' H i : size (slh_node_ids H i) = 2 ^ H - 1.
Proof. by rewrite -(slh_node_ids_size H i) subn1. Qed.

Definition slh_xmss_inner_total : nat :=
  size slh_xmss_trees * (2 ^ slh_xmss_height - 1).

Definition slh_fors_inner_total : nat :=
  slh_fors_instance_count * (slh_fors_count * (2 ^ slh_fors_height - 1)).

Definition slh_tree_budget : nat := slh_xmss_inner_total + slh_fors_inner_total.

Lemma slh_xmss_forest_inner_size pp keys :
  size (slh_xmss_forest_inner pp keys) = slh_xmss_inner_total.
Proof.
rewrite /slh_xmss_forest_inner /slh_xmss_inner_total.
apply: (size_flatten_const (fun lt => [seq slh_xmss_inner_call pp keys
  (lt.1, lt.2, 0) hp | hp <- slh_node_ids slh_xmss_height 0])).
move=> lt _.
by rewrite size_map slh_node_ids_size'.
Qed.

Lemma slh_fors_inst_inner_size pp keys a :
  size (slh_fors_inst_inner pp keys a) = slh_fors_count * (2 ^ slh_fors_height - 1).
Proof.
rewrite /slh_fors_inst_inner.
have := size_flatten_const (fun j => [seq slh_fors_inner_call pp keys a hp
  | hp <- slh_node_ids slh_fors_height j]) (iota 0 slh_fors_count)
  (2 ^ slh_fors_height - 1).
rewrite size_iota => h.
apply: h.
move=> j _.
by rewrite size_map slh_node_ids_size'.
Qed.

Lemma slh_fors_forest_targets_size pp keys :
  size (slh_fors_forest_targets pp keys) = slh_fors_inner_total.
Proof.
rewrite /slh_fors_forest_targets /slh_fors_inner_total.
have := size_flatten_const (fun n => slh_fors_inst_inner pp keys (slh_fors_inst n))
  (iota 0 slh_fors_instance_count) (slh_fors_count * (2 ^ slh_fors_height - 1)).
rewrite size_iota => h.
apply: h.
move=> n _.
exact: slh_fors_inst_inner_size.
Qed.

Local Opaque slh_xmss_inner_total slh_fors_inner_total slh_xmss_forest_inner
  slh_fors_forest_targets.

Lemma slh_tree_targets_size pp keys :
  size (slh_xmss_forest_inner pp keys ++ slh_fors_forest_targets pp keys) =
  slh_xmss_inner_total + slh_fors_inner_total.
Proof.
exact: (etrans (size_cat _ _) (f_equal2 addn
  (slh_xmss_forest_inner_size pp keys) (slh_fors_forest_targets_size pp keys))).
Qed.
