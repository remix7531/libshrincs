(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.schedule

    Natural-number slots enumerate stateless PRF coordinates. Their size,
    membership and injective word encoding are proved without expanding
    concrete ranges. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games prf.inputs prf.schedule.
From Shrincs.internal.ssprove.shrincs Require Import prf.inputs.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.

Definition shrincs_slh_prf_slots (trees leaves n : nat) : seq (nat * (nat * nat)) :=
  [seq (t, kj) | t <- iota 0 trees,
    kj <- [seq (k, j) | k <- iota 0 leaves, j <- iota 0 n]].

Lemma shrincs_slh_prf_slots_size trees leaves n :
  size (shrincs_slh_prf_slots trees leaves n) = trees * leaves * n.
Proof.
by rewrite /shrincs_slh_prf_slots !size_allpairs !size_iota mulnA.
Qed.

Lemma shrincs_slh_prf_slots_uniq trees leaves n :
  uniq (shrincs_slh_prf_slots trees leaves n).
Proof.
rewrite /shrincs_slh_prf_slots.
apply: allpairs_uniq; first exact: iota_uniq.
- apply: allpairs_uniq; [exact: iota_uniq | exact: iota_uniq | ].
  by move=> [k j] [k' j'] _ _ [-> ->].
- by move=> [t kj] [t' kj'] _ _ [-> ->].
Qed.

Lemma shrincs_slh_prf_slots_mem trees leaves n t k j :
  ((t, (k, j)) \in shrincs_slh_prf_slots trees leaves n) =
    ((t < trees) && (k < leaves) && (j < n)).
Proof.
apply/idP/idP.
- move/allpairsP=> [[t' kj] [ht hkj he]].
  case: he => he0 he1.
  subst t' kj.
  case/allpairsP: hkj => [[k' j'] [hk hj he]].
  case: he => he0 he1.
  subst k' j'.
  move: ht hk hj.
  rewrite !mem_iota !add0n !leq0n !andTb.
  by move=> -> -> ->.
- move/andP=> [/andP [ht hk] hj].
  apply/allpairsP.
  exists (t, (k, j)); split; last reflexivity.
  + by rewrite mem_iota add0n leq0n.
  + apply/allpairsP.
    exists (k, j); split; last reflexivity.
    * by rewrite mem_iota add0n leq0n.
    * by rewrite mem_iota add0n leq0n.
Qed.

Lemma shrincs_prf_uint_inj (ws : wsize) i j :
  (Z.of_nat i < wbase ws)%Z -> (Z.of_nat j < wbase ws)%Z ->
  uint ws i = uint ws j -> i = j.
Proof.
move=> hi hj /(congr1 (@wunsigned ws)).
rewrite /uint !wunsigned_repr_small; try by split; [exact: Znat.Nat2Z.is_nonneg|].
exact: Znat.Nat2Z.inj.
Qed.

Lemma shrincs_prf_uint_range (ws : wsize) count i :
  (Z.of_nat count <= wbase ws)%Z -> i < count ->
  (Z.of_nat i < wbase ws)%Z.
Proof.
move=> hc /ltP /Znat.Nat2Z.inj_lt hi.
exact: Z.lt_le_trans hi hc.
Qed.

Lemma shrincs_slh_prf_slot_inj (wt wk wj : wsize) trees leaves n :
  (Z.of_nat trees <= wbase wt)%Z ->
  (Z.of_nat leaves <= wbase wk)%Z ->
  (Z.of_nat n <= wbase wj)%Z ->
  {in shrincs_slh_prf_slots trees leaves n &, injective
    (fun x : nat * (nat * nat) =>
      (uint wt x.1, uint wk x.2.1, uint wj x.2.2))}.
Proof.
move=> ht hk hj [t [k j]] [t' [k' j']].
rewrite !shrincs_slh_prf_slots_mem.
move=> /andP [/andP [ht0 hk0] hj0] /andP [/andP [ht1 hk1] hj1] he.
have et := @shrincs_prf_uint_inj wt t t'
  (@shrincs_prf_uint_range wt trees t ht ht0)
  (@shrincs_prf_uint_range wt trees t' ht ht1)
  (congr1 (fun x : word wt * word wk * word wj => x.1.1) he).
have ek := @shrincs_prf_uint_inj wk k k'
  (@shrincs_prf_uint_range wk leaves k hk hk0)
  (@shrincs_prf_uint_range wk leaves k' hk hk1)
  (congr1 (fun x : word wt * word wk * word wj => x.1.2) he).
have ej := @shrincs_prf_uint_inj wj j j'
  (@shrincs_prf_uint_range wj n j hj hj0)
  (@shrincs_prf_uint_range wj n j' hj hj1)
  (congr1 (fun x : word wt * word wk * word wj => x.2) he).
by rewrite et ek ej.
Qed.

Definition shrincs_slh_prf_queries pp (fors : bool) layer trees leaves n :=
  [seq (if fors then shrincs_slh_fors_prf_input else shrincs_slh_wots_prf_input)
    pp layer (uint U64 x.1) (uint U32 x.2.1) (uint U32 x.2.2)
    | x <- shrincs_slh_prf_slots trees leaves n].

Lemma shrincs_slh_prf_queries_size pp fors layer trees leaves n :
  size (shrincs_slh_prf_queries pp fors layer trees leaves n) =
    trees * leaves * n.
Proof.
by rewrite /shrincs_slh_prf_queries size_map shrincs_slh_prf_slots_size.
Qed.

Lemma shrincs_slh_prf_queries_mem pp fors layer trees leaves n t k j :
  t < trees -> k < leaves -> j < n ->
  (if fors then shrincs_slh_fors_prf_input else shrincs_slh_wots_prf_input)
    pp layer (uint U64 t) (uint U32 k) (uint U32 j) \in
    shrincs_slh_prf_queries pp fors layer trees leaves n.
Proof.
move=> ht hk hj.
apply/mapP.
exists (t, (k, j)); last reflexivity.
by rewrite shrincs_slh_prf_slots_mem ht hk hj.
Qed.

Lemma shrincs_slh_prf_queries_uniq pp fors layer trees leaves n :
  (Z.of_nat trees <= wbase U64)%Z ->
  (Z.of_nat leaves <= wbase U32)%Z ->
  (Z.of_nat n <= wbase U32)%Z ->
  uniq (shrincs_slh_prf_queries pp fors layer trees leaves n).
Proof.
move=> ht hk hj.
rewrite /shrincs_slh_prf_queries map_inj_in_uniq.
- move=> x y hx hy he.
  apply: (@shrincs_slh_prf_slot_inj U64 U32 U32 trees leaves n ht hk hj x y hx hy).
  case: fors he => he.
  + have h := shrincs_slh_fors_prf_input_inj _ _ _ _ _ _ _ _ _ _ he.
    exact: (congr1 (fun x : bytes 16 * UInt8 * UInt64 * UInt32 * UInt32 =>
      (x.1.1.2, x.1.2, x.2)) h).
  + have h := shrincs_slh_wots_prf_input_inj _ _ _ _ _ _ _ _ _ _ he.
    exact: (congr1 (fun x : bytes 16 * UInt8 * UInt64 * UInt32 * UInt32 =>
      (x.1.1.2, x.1.2, x.2)) h).
- exact: shrincs_slh_prf_slots_uniq.
Qed.

Lemma shrincs_slh_prf_queries_disjoint pp pp' fors fors' l l' t t' k k' n n' x :
  ((fors != fors') || (l != l'))%B ->
  x \in shrincs_slh_prf_queries pp fors l t k n ->
  x \notin shrincs_slh_prf_queries pp' fors' l' t' k' n'.
Proof.
move=> hd /mapP [a ha ->].
apply/negP=> /mapP [a' ha' he].
case: fors fors' hd he => [] [] hd he.
- have h := shrincs_slh_fors_prf_input_inj _ _ _ _ _ _ _ _ _ _ he.
  have hl : l = l' := congr1
    (fun x : bytes 16 * UInt8 * UInt64 * UInt32 * UInt32 => x.1.1.1.2) h.
  by rewrite hl !eqxx in hd.
- exact: (shrincs_prf_wots_fors_disjoint _ _ _ _ _ _ _ _ _ _ (esym he)).
- exact: (shrincs_prf_wots_fors_disjoint _ _ _ _ _ _ _ _ _ _ he).
- have h := shrincs_slh_wots_prf_input_inj _ _ _ _ _ _ _ _ _ _ he.
  have hl : l = l' := congr1
    (fun x : bytes 16 * UInt8 * UInt64 * UInt32 * UInt32 => x.1.1.1.2) h.
  by rewrite hl !eqxx in hd.
Qed.

Lemma shrincs_prf_sf_slh_queries_disjoint pp pp' b d as_ fors l t k n x :
  x \in shrincs_fxmss_prf_queries pp b d as_ ->
  x \notin shrincs_slh_prf_queries pp' fors l t k n.
Proof.
move/allpairsP=> [[a j] [ha hj ->]].
apply/negP=> /mapP [a' ha' he].
case: fors he => he.
- exact: (shrincs_prf_sf_fors_disjoint _ _ _ _ _ _ _ _ _ _ he).
- exact: (shrincs_prf_sf_wots_disjoint _ _ _ _ _ _ _ _ _ _ he).
Qed.

Definition shrincs_slh_wots_prf_queries pp (layers : seq (UInt8 * nat)) leaves n :=
  flatten [seq shrincs_slh_prf_queries pp false l.1 l.2 leaves n | l <- layers].

Lemma shrincs_slh_wots_prf_queries_size pp layers leaves n :
  size (shrincs_slh_wots_prf_queries pp layers leaves n) =
    sumn [seq l.2 | l <- layers] * leaves * n.
Proof.
elim: layers => [|[l t] layers ih]; first by rewrite mul0n.
rewrite /shrincs_slh_wots_prf_queries /= size_cat shrincs_slh_prf_queries_size.
by rewrite -/shrincs_slh_wots_prf_queries ih !mulnDl.
Qed.

Lemma shrincs_slh_wots_prf_queries_uniq pp layers leaves n :
  uniq [seq l.1 | l <- layers] ->
  all (fun l => (Z.of_nat l.2 <=? wbase U64)%Z) layers ->
  (Z.of_nat leaves <= wbase U32)%Z -> (Z.of_nat n <= wbase U32)%Z ->
  uniq (shrincs_slh_wots_prf_queries pp layers leaves n).
Proof.
move=> hu ht hk hj.
elim: layers hu ht => [|[l t] layers ih] hu ht; first by [].
move/andP: hu => [hl hu].
move/andP: ht => [/Z.leb_le ht hts].
rewrite /shrincs_slh_wots_prf_queries /= cat_uniq.
apply/and3P; split.
- exact: shrincs_slh_prf_queries_uniq ht hk hj.
- apply/negP=> /hasP [x hx hxm].
  move/flattenP: hx => [qs /mapP [a ha ->] hx].
  have hla : l != a.1.
  { apply/eqP=> he.
    move/negP: hl; apply.
    apply/mapP; exists a; first exact: ha.
    exact: he. }
  have hd : ((false != false) || (l != a.1))%B by rewrite eqxx /=.
  have hn := shrincs_slh_prf_queries_disjoint _ _ _ _ _ _ _ _ _ _ _ _ _ hd hxm.
  exact: (negP (hn pp a.2 leaves n) hx).
- exact: ih hu hts.
Qed.

Lemma shrincs_slh_wots_prf_queries_mem pp layers leaves n l t k :
  (l, t) \in layers -> k < t ->
  forall a c, a < leaves -> c < n ->
  shrincs_slh_wots_prf_input pp l (uint U64 k) (uint U32 a) (uint U32 c) \in
    shrincs_slh_wots_prf_queries pp layers leaves n.
Proof.
move=> hl hk a c ha hc.
apply/flattenP.
exists (shrincs_slh_prf_queries pp false l t leaves n).
- apply/mapP; exists (l, t); [exact: hl | reflexivity].
- exact: shrincs_slh_prf_queries_mem hk ha hc.
Qed.

Definition shrincs_prf_queries pp b d as_ layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets :=
  shrincs_fxmss_prf_queries pp b d as_ ++
  shrincs_slh_wots_prf_queries pp layers leaves chains ++
  shrincs_slh_prf_queries pp true fors_layer fors_trees fors_leaves fors_secrets.

Lemma shrincs_prf_queries_size pp b d as_ layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets :
  size (shrincs_prf_queries pp b d as_ layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets) =
  size as_ * wots_c_chain_count +
  (sumn [seq l.2 | l <- layers] * leaves * chains +
    fors_trees * fors_leaves * fors_secrets).
Proof.
by rewrite /shrincs_prf_queries !size_cat shrincs_fxmss_prf_queries_size
  shrincs_slh_wots_prf_queries_size shrincs_slh_prf_queries_size.
Qed.

Lemma shrincs_prf_queries_uniq pp b d as_ layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets :
  uniq as_ -> uniq [seq l.1 | l <- layers] ->
  all (fun l => (Z.of_nat l.2 <=? wbase U64)%Z) layers ->
  (Z.of_nat leaves <= wbase U32)%Z -> (Z.of_nat chains <= wbase U32)%Z ->
  (Z.of_nat fors_trees <= wbase U64)%Z ->
  (Z.of_nat fors_leaves <= wbase U32)%Z ->
  (Z.of_nat fors_secrets <= wbase U32)%Z ->
  uniq (shrincs_prf_queries pp b d as_ layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets).
Proof.
move=> hs hl ht hk hc hft hfk hfc.
rewrite /shrincs_prf_queries cat_uniq.
apply/and3P; split.
- exact: shrincs_fxmss_prf_queries_uniq hs.
- apply/negP=> /hasP [x hx hsf].
  have hn := shrincs_prf_sf_slh_queries_disjoint _ _ _ _ _ _ _ _ _ _ _ hsf.
  move: hx; rewrite mem_cat; move/orP=> [hw|hf].
  + move/flattenP: hw => [qs /mapP [a ha ->] hx].
    exact: (negP (hn pp false a.1 a.2 leaves chains) hx).
  + exact: (negP (hn pp true fors_layer fors_trees fors_leaves fors_secrets) hf).
- rewrite cat_uniq.
  apply/and3P; split.
  + exact: shrincs_slh_wots_prf_queries_uniq hl ht hk hc.
  + apply/negP=> /hasP [x hf hw].
    move/flattenP: hw => [qs /mapP [a ha ->] hx].
    have hd : ((false != true) || (a.1 != fors_layer))%B by [].
    have hn := shrincs_slh_prf_queries_disjoint _ _ _ _ _ _ _ _ _ _ _ _ _ hd hx.
    exact: (negP (hn pp fors_trees fors_leaves fors_secrets) hf).
  + exact: shrincs_slh_prf_queries_uniq hft hfk hfc.
Qed.

Lemma shrincs_slh_wots_prf_queries_five_size pp l0 l1 l2 l3 l4
    h0 h1 h2 h3 h4 height chains :
  size (shrincs_slh_wots_prf_queries pp
    [:: (l0, 2 ^ h0); (l1, 2 ^ h1); (l2, 2 ^ h2);
        (l3, 2 ^ h3); (l4, 2 ^ h4)] (2 ^ height) chains) =
  (2 ^ (h0 + height) + 2 ^ (h1 + height) + 2 ^ (h2 + height) +
    2 ^ (h3 + height) + 2 ^ (h4 + height)) * chains.
Proof.
rewrite shrincs_slh_wots_prf_queries_size /= addn0 !mulnDl -!expnD.
by rewrite !addnA.
Qed.

Lemma shrincs_slh_fors_prf_queries_size pp layer tree_height leaf_height
    forests height :
  size (shrincs_slh_prf_queries pp true layer (2 ^ tree_height)
    (2 ^ leaf_height) (forests * 2 ^ height)) =
    2 ^ (tree_height + leaf_height) * forests * 2 ^ height.
Proof.
by rewrite shrincs_slh_prf_queries_size expnD mulnA.
Qed.

Lemma shrincs_prf_sf_schedule_bound b d capacity :
  shrincs_fxmss_leaf_count b d <= capacity ->
  size (shrincs_fxmss_schedule (b, d)) <= capacity.
Proof.
move=> hc.
apply: leq_trans _ hc.
rewrite /shrincs_fxmss_schedule size_pmap -[leqRHS](size_iota 0).
exact: count_size.
Qed.

Lemma shrincs_prf_queries_five_budget pp b d as_ capacity l0 l1 l2 l3 l4
    h0 h1 h2 h3 h4 height chains fors_layer tree_height leaf_height forests
    fors_height :
  size as_ <= capacity ->
  size (shrincs_prf_queries pp b d as_
    [:: (l0, 2 ^ h0); (l1, 2 ^ h1); (l2, 2 ^ h2);
        (l3, 2 ^ h3); (l4, 2 ^ h4)] (2 ^ height) chains
    fors_layer (2 ^ tree_height) (2 ^ leaf_height) (forests * 2 ^ fors_height)) <=
  capacity * wots_c_chain_count +
    ((2 ^ (h0 + height) + 2 ^ (h1 + height) + 2 ^ (h2 + height) +
      2 ^ (h3 + height) + 2 ^ (h4 + height)) * chains +
     2 ^ (tree_height + leaf_height) * forests * 2 ^ fors_height).
Proof.
move=> hs.
rewrite /shrincs_prf_queries
  (size_cat (shrincs_fxmss_prf_queries pp b d as_))
  (size_cat (shrincs_slh_wots_prf_queries pp
    [:: (l0, 2 ^ h0); (l1, 2 ^ h1); (l2, 2 ^ h2); (l3, 2 ^ h3); (l4, 2 ^ h4)]
    (2 ^ height) chains))
  shrincs_fxmss_prf_queries_size shrincs_slh_wots_prf_queries_five_size
  shrincs_slh_fors_prf_queries_size leq_add2r.
exact: leq_mul hs (leqnn _).
Qed.

Lemma shrincs_prf_power_word_bound (ws : wsize) height :
  height <= nat_of_wsize ws -> (Z.of_nat (2 ^ height) <= wbase ws)%Z.
Proof.
move=> /leP /Znat.Nat2Z.inj_le hh.
rewrite shape.Z_of_nat_expn2 /wbase /modulus Zpower.two_power_nat_equiv.
apply: Z.pow_le_mono_r; [exact: Z.lt_0_2 | exact: hh].
Qed.

Lemma shrincs_prf_count_word_bound (ws : wsize) n bits :
  n <= 2 ^ bits -> bits <= nat_of_wsize ws ->
  (Z.of_nat n <= wbase ws)%Z.
Proof.
move=> /leP /Znat.Nat2Z.inj_le hn hb.
exact: Z.le_trans hn (shrincs_prf_power_word_bound ws bits hb).
Qed.

Lemma shrincs_prf_product_word_bound (ws : wsize) count height padding :
  count <= 2 ^ padding -> padding + height <= nat_of_wsize ws ->
  (Z.of_nat (count * 2 ^ height) <= wbase ws)%Z.
Proof.
move=> hc hh.
apply: (@shrincs_prf_count_word_bound ws _ (padding + height)) hh.
rewrite expnD.
exact: leq_mul hc (leqnn _).
Qed.

Lemma shrincs_slh_layers_five_range l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 :
  h0 <= nat_of_wsize U64 -> h1 <= nat_of_wsize U64 ->
  h2 <= nat_of_wsize U64 -> h3 <= nat_of_wsize U64 ->
  h4 <= nat_of_wsize U64 ->
  all (fun l : UInt8 * nat => (Z.of_nat l.2 <=? wbase U64)%Z)
    [:: (l0, 2 ^ h0); (l1, 2 ^ h1); (l2, 2 ^ h2);
        (l3, 2 ^ h3); (l4, 2 ^ h4)].
Proof.
move=> h0b h1b h2b h3b h4b.
rewrite /= andbT.
apply/and5P; split; apply/Z.leb_le.
- exact: shrincs_prf_power_word_bound h0b.
- exact: shrincs_prf_power_word_bound h1b.
- exact: shrincs_prf_power_word_bound h2b.
- exact: shrincs_prf_power_word_bound h3b.
- exact: shrincs_prf_power_word_bound h4b.
Qed.
Lemma shrincs_prf_queries_mem pp b d as_ layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets x :
  (x \in shrincs_prf_queries pp b d as_ layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets) =
  ((x \in shrincs_fxmss_prf_queries pp b d as_) ||
   (x \in shrincs_slh_wots_prf_queries pp layers leaves chains) ||
   (x \in shrincs_slh_prf_queries pp true fors_layer
     fors_trees fors_leaves fors_secrets))%B.
Proof. by rewrite /shrincs_prf_queries !mem_cat orbA. Qed.

Lemma shrincs_prf_queries_nonempty pp b d as_ layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets :
  0 < fors_trees -> 0 < fors_leaves -> 0 < fors_secrets ->
  shrincs_prf_queries pp b d as_ layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets != [::].
Proof.
move=> ht hk hn.
by rewrite -size_eq0 -lt0n shrincs_prf_queries_size !addn_gt0 !muln_gt0
  ht hk hn !andbT !orbT.
Qed.

Lemma shrincs_prf_power_positive height : 0 < 2 ^ height.
Proof. by rewrite expn_gt0. Qed.

Lemma shrincs_prf_forest_positive forests height :
  0 < forests -> 0 < forests * 2 ^ height.
Proof. by move=> hf; rewrite muln_gt0 hf shrincs_prf_power_positive. Qed.

Definition shrincs_prf_schedule pp b d :=
  shrincs_prf_queries pp b (uint U8 d) (shrincs_fxmss_schedule (b, d))
    [:: (uint U8 0, 2 ^ 36); (uint U8 1, 2 ^ 27); (uint U8 2, 2 ^ 18);
        (uint U8 3, 2 ^ 9); (uint U8 4, 2 ^ 0)] (2 ^ 9) 35
    (uint U8 0) (2 ^ 36) (2 ^ 9) (10 * 2 ^ 13).

Definition shrincs_prf_budget : nat :=
  2 ^ 64 * wots_c_chain_count +
    ((2 ^ 45 + 2 ^ 36 + 2 ^ 27 + 2 ^ 18 + 2 ^ 9) * 35 +
     2 ^ 45 * 10 * 2 ^ 13).

Corollary shrincs_prf_schedule_budget pp b d :
  shrincs_fxmss_structure_legal b d ->
  size (shrincs_prf_schedule pp b d) <= shrincs_prf_budget.
Proof.
exact (fun hl => @shrincs_prf_queries_five_budget pp b (uint U8 d)
  (shrincs_fxmss_schedule (b, d)) (2 ^ 64)
  (uint U8 0) (uint U8 1) (uint U8 2) (uint U8 3) (uint U8 4)
  36 27 18 9 0 9 35 (uint U8 0) 36 9 10 13
  (@shrincs_prf_sf_schedule_bound b d (2 ^ 64)
    (shrincs_fxmss_leaf_count_bound b d hl))).
Qed.

Corollary shrincs_prf_schedule_uniq pp b d : uniq (shrincs_prf_schedule pp b d).
Proof.
exact (@shrincs_prf_queries_uniq pp b (uint U8 d) (shrincs_fxmss_schedule (b, d))
  [:: (uint U8 0, 2 ^ 36); (uint U8 1, 2 ^ 27); (uint U8 2, 2 ^ 18);
      (uint U8 3, 2 ^ 9); (uint U8 4, 2 ^ 0)] (2 ^ 9) 35
  (uint U8 0) (2 ^ 36) (2 ^ 9) (10 * 2 ^ 13)
  (shrincs_fxmss_prf_schedule_uniq (b, d)) isT
  (@shrincs_slh_layers_five_range (uint U8 0) (uint U8 1) (uint U8 2)
    (uint U8 3) (uint U8 4) 36 27 18 9 0 isT isT isT isT isT)
  (@shrincs_prf_power_word_bound U32 9 isT)
  (@shrincs_prf_count_word_bound U32 35 6 isT isT)
  (@shrincs_prf_power_word_bound U64 36 isT)
  (@shrincs_prf_power_word_bound U32 9 isT)
  (@shrincs_prf_product_word_bound U32 10 13 4 isT isT)).
Qed.

Corollary shrincs_prf_schedule_nonempty pp b d : shrincs_prf_schedule pp b d != [::].
Proof.
exact (@shrincs_prf_queries_nonempty pp b (uint U8 d) (shrincs_fxmss_schedule (b, d))
  [:: (uint U8 0, 2 ^ 36); (uint U8 1, 2 ^ 27); (uint U8 2, 2 ^ 18);
      (uint U8 3, 2 ^ 9); (uint U8 4, 2 ^ 0)] (2 ^ 9) 35
  (uint U8 0) (2 ^ 36) (2 ^ 9) (10 * 2 ^ 13)
  (shrincs_prf_power_positive 36) (shrincs_prf_power_positive 9)
  (@shrincs_prf_forest_positive 10 13 isT)).
Qed.
