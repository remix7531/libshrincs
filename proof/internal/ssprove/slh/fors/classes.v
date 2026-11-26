(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.classes

    FORS hash tweaks and their static target classes. A FORS leaf is the
    tag-3 address with height field zero, an inner FORS node is the same tag
    with a positive height field, and the root-list compression is tag 4.
    The model hash at these addresses is the tweakable hash at the packed
    tweak, so a model collision is a collision of the public hash game. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape hash.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.fors bridge.table.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt Lia.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.

(** The FORS branch of the union tree class: type 3 with a positive height
    field, exactly the second disjunct of the union class. *)
Definition slh_fors_inner_class (t : tweak) : bool :=
  (t.1.1.1.2 == SL_FORS_TREE) && (t.1.2 != uint U32 0).

Definition slh_fors_tweak (a : shrincs_slh_coord) (height index : nat) :
    tweak :=
  tweak_of (ForsTree (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)
    (uint U32 height) (uint U32 index)).

Definition slh_fors_roots_tweak (a : shrincs_slh_coord) : tweak :=
  tweak_of (ForsRoots (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)).

Lemma slh_fors_leaf_tweak_class a index :
  slh_fors_leaf_class (slh_fors_tweak a 0 index).
Proof. by rewrite /slh_fors_leaf_class /slh_fors_tweak /= !eqxx. Qed.

Lemma slh_fors_roots_tweak_class a :
  slh_fors_roots_class (slh_fors_roots_tweak a).
Proof. by rewrite /slh_fors_roots_class /slh_fors_roots_tweak /= eqxx. Qed.

(** Words below the field width encode injectively. *)
Lemma slh_fors_uint_inj (ws : wsize) (i j : nat) :
  (Z.of_nat i < wbase ws)%Z -> (Z.of_nat j < wbase ws)%Z ->
  uint ws i = uint ws j -> i = j.
Proof.
move=> hi hj /(congr1 (@wunsigned ws)).
rewrite /uint !wunsigned_repr_small; try by split; [exact: Znat.Nat2Z.is_nonneg|].
exact: Znat.Nat2Z.inj.
Qed.

Lemma slh_fors_inner_tweak_class a height index :
  (0 < height)%nat -> (Z.of_nat height < wbase U32)%Z ->
  slh_fors_inner_class (slh_fors_tweak a height index).
Proof.
move=> h0 hb.
rewrite /slh_fors_inner_class /slh_fors_tweak /= eqxx /=.
apply/negP => /eqP he.
have h := @slh_fors_uint_inj U32 height 0 hb ltac:(by []) he.
by move: h0; rewrite h.
Qed.

Lemma slh_fors_height_word k :
  (k < slh_fors_height)%nat -> (Z.of_nat k.+1 < wbase U32)%Z.
Proof.
move/ltP => hk.
change (Z.of_nat k.+1 < 2 ^ 32)%Z.
rewrite Znat.Nat2Z.inj_succ.
change slh_fors_height with 13 in hk.
lia.
Qed.

Lemma slh_fors_leaf_not_inner t :
  slh_fors_leaf_class t -> ~~ slh_fors_inner_class t.
Proof.
rewrite /slh_fors_leaf_class /slh_fors_inner_class => /andP[h1 h2].
by rewrite h1 (eqP h2) eqxx.
Qed.

Lemma slh_fors_leaf_not_roots t :
  slh_fors_leaf_class t -> ~~ slh_fors_roots_class t.
Proof.
rewrite /slh_fors_leaf_class /slh_fors_roots_class => /andP[/eqP h1 _].
rewrite h1.
by apply/negP => /eqP.
Qed.

Lemma slh_fors_inner_not_roots t :
  slh_fors_inner_class t -> ~~ slh_fors_roots_class t.
Proof.
rewrite /slh_fors_inner_class /slh_fors_roots_class => /andP[/eqP h1 _].
rewrite h1.
by apply/negP => /eqP.
Qed.

(** Distinct nodes of the forest have distinct tweaks. *)
Lemma slh_fors_tweak_inj a a' h h' i i' :
  (Z.of_nat a.1.1 < wbase U8)%Z -> (Z.of_nat a.1.2 < wbase U64)%Z ->
  (Z.of_nat a.2 < wbase U32)%Z ->
  (Z.of_nat a'.1.1 < wbase U8)%Z -> (Z.of_nat a'.1.2 < wbase U64)%Z ->
  (Z.of_nat a'.2 < wbase U32)%Z ->
  (Z.of_nat h < wbase U32)%Z -> (Z.of_nat h' < wbase U32)%Z ->
  (Z.of_nat i < wbase U32)%Z -> (Z.of_nat i' < wbase U32)%Z ->
  slh_fors_tweak a h i = slh_fors_tweak a' h' i' ->
  (a, h, i) = (a', h', i').
Proof.
case: a => [[l t] k]; case: a' => [[l' t'] k'] /=.
move=> hl ht hk hl' ht' hk' hh hh' hi hi' he.
rewrite /slh_fors_tweak /tweak_of /= in he.
have el : uint U8 l = uint U8 l' := congr1 (fun x : tweak => x.1.1.1.1.1) he.
have et : uint U64 t = uint U64 t' := congr1 (fun x : tweak => x.1.1.1.1.2) he.
have ek : uint U32 k = uint U32 k' := congr1 (fun x : tweak => x.1.1.2) he.
have eh : uint U32 h = uint U32 h' := congr1 (fun x : tweak => x.1.2) he.
have ei : uint U32 i = uint U32 i' := congr1 (fun x : tweak => x.2) he.
by rewrite (@slh_fors_uint_inj _ _ _ hl hl' el)
  (@slh_fors_uint_inj _ _ _ ht ht' et) (@slh_fors_uint_inj _ _ _ hk hk' ek)
  (@slh_fors_uint_inj _ _ _ hh hh' eh) (@slh_fors_uint_inj _ _ _ hi hi' ei).
Qed.

(** The model hash at a FORS address is the tweakable hash at its tweak. *)
Lemma slh_fors_leaf_hash_th pp a index (x : bytes 16) :
  shrincs_slh_sha256_hash pp (shrincs_slh_fors_address a 0 index) [:: x] =
  Th pp (slh_fors_tweak a 0 index) (tval x).
Proof. by []. Qed.

Lemma slh_fors_inner_hash_th pp a height index (x y : bytes 16) :
  (0 < height)%nat ->
  shrincs_slh_sha256_hash pp (shrincs_slh_fors_address a height index) [:: x; y] =
  Th pp (slh_fors_tweak a height index) (tval x ++ tval y).
Proof.
move=> h0.
rewrite /shrincs_slh_sha256_hash /shrincs_slh_fors_address
  /shrincs_slh_address_of /=.
have -> : (height == 0) = false by case: height h0.
reflexivity.
Qed.

Lemma slh_fors_roots_hash_th pp a (roots : seq (bytes 16)) :
  size roots = 10 ->
  shrincs_slh_sha256_hash pp (shrincs_slh_fors_roots_address a) roots =
  Th pp (slh_fors_roots_tweak a) (flatten [seq tval r | r <- roots]).
Proof.
move=> hs.
have hsz : size (flatten [seq tval r | r <- roots]) = SPHX_FORS_COUNT * 16.
{ rewrite size_flatten /shape -map_comp.
  have -> : [seq size (tval r) | r <- roots] = nseq (size roots) 16.
  { elim: roots {hs} => [|r rs ih] //=.
    by rewrite size_tuple ih. }
  rewrite sumn_nseq hs.
  by []. }
have hsl : slice (flatten [seq tval r | r <- roots]) 0 (SPHX_FORS_COUNT * 16) =
    flatten [seq tval r | r <- roots] :> seq UInt8.
{ rewrite /slice.
  change ([seq nth (uint U8 0) (flatten [seq tval r | r <- roots]) i
    | i <- iota 0 (SPHX_FORS_COUNT * 16)] = flatten [seq tval r | r <- roots]).
  rewrite (map_nth_iota0 (uint U8 0) (eq_leq (esym hsz))).
  by rewrite -hsz take_size. }
rewrite /shrincs_slh_sha256_hash /shrincs_slh_fors_roots_address
  /shrincs_slh_address_of /=.
rewrite /T_k /Th /tweak_of /to_bytes /=.
rewrite hsl.
reflexivity.
Qed.
