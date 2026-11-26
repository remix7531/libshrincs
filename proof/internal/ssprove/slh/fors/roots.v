(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.roots

    A forged FORS signature that recovers the honest public key either
    recovers different tree roots with the same compression, or recovers the
    honest roots and differs from the honest signature at one component. The
    first case is the root-list compression event of the q5 hop. The second
    case is a leaf collision (q7) or an inner node collision (q4). *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.merkle model.fors bridge.table fors.tree fors.classes.

Unset Implicit Arguments.

Section ForsSignature.
Context (P : slh_params) (pp : slh_PP P) (sk : slh_Key P)
  (a : shrincs_slh_coord).

(** The ten tree roots a signature recovers, and the honest ones. *)
Definition slh_fors_recovered_roots (indices : shrincs_slh_fors_indices)
    (fs : shrincs_slh_fors_signature P) : slh_fors_count.-tuple (slh_N P) :=
  [tuple let index := shrincs_slh_fors_index indices j in
    let component := tnth fs j in
    shrincs_slh_merkle_recover (shrincs_slh_fors_hash P pp a)
      slh_fors_height index component.2
      (slh_hash P pp (shrincs_slh_fors_address a 0 index) [:: component.1])
    | j < slh_fors_count].

Definition slh_fors_honest_roots : slh_fors_count.-tuple (slh_N P) :=
  [tuple shrincs_slh_fors_node P pp sk a slh_fors_height j
    | j < slh_fors_count].

Lemma slh_fors_recover_roots indices fs :
  shrincs_slh_fors_recover P pp a indices fs =
  slh_hash P pp (shrincs_slh_fors_roots_address a)
    (slh_fors_recovered_roots indices fs).
Proof. by []. Qed.

Lemma slh_fors_public_roots :
  shrincs_slh_fors_public P pp sk a =
  slh_hash P pp (shrincs_slh_fors_roots_address a) slh_fors_honest_roots.
Proof. by []. Qed.

(** Different root lists with equal compression: the q5 event. *)
Definition slh_fors_roots_collision indices fs : Prop :=
  slh_fors_recovered_roots indices fs <> slh_fors_honest_roots /\
  slh_hash P pp (shrincs_slh_fors_roots_address a)
    (slh_fors_recovered_roots indices fs) =
  slh_hash P pp (shrincs_slh_fors_roots_address a) slh_fors_honest_roots.

(** The first inconsistency of a forged FORS signature with the honest
    public key. *)
Lemma slh_fors_forgery_classify indices fs :
  shrincs_slh_fors_recover P pp a indices fs =
    shrincs_slh_fors_public P pp sk a ->
  fs <> shrincs_slh_fors_sign P pp sk a indices ->
  slh_fors_roots_collision indices fs \/
  exists j : 'I_slh_fors_count,
    slh_fors_leaf_collision P pp sk a (shrincs_slh_fors_index indices j)
      (tnth fs j).1 \/
    slh_fors_inner_collision P pp sk a (shrincs_slh_fors_index indices j).
Proof.
move=> hrec hne.
rewrite slh_fors_recover_roots slh_fors_public_roots in hrec.
case hroots: (slh_fors_recovered_roots indices fs == slh_fors_honest_roots).
- (* The roots agree, so some component differs from the honest one. *)
  right.
  have hex : exists j : 'I_slh_fors_count,
      tnth fs j <> tnth (shrincs_slh_fors_sign P pp sk a indices) j.
  { apply/boolp.existsNP => hall.
    apply: hne.
    apply: eq_from_tnth => j.
    exact: hall. }
  have [j hj] := hex.
  exists j.
  have hroot : tnth (slh_fors_recovered_roots indices fs) j =
      tnth slh_fors_honest_roots j by rewrite (eqP hroots).
  rewrite !tnth_mktuple in hroot.
  rewrite tnth_mktuple /= in hj.
  have hroot' : shrincs_slh_merkle_recover (shrincs_slh_fors_hash P pp a)
      slh_fors_height (shrincs_slh_fors_index indices j) (tnth fs j).2
      (slh_hash P pp
        (shrincs_slh_fors_address a 0 (shrincs_slh_fors_index indices j))
        [:: (tnth fs j).1]) =
    shrincs_slh_fors_node P pp sk a slh_fors_height
      (shrincs_slh_fors_index indices j %/ 2 ^ slh_fors_height).
  { rewrite shrincs_slh_fors_index_root.
    exact: hroot. }
  have hsize : size (tnth fs j).2 = slh_fors_height by rewrite size_tuple.
  have hcol := @slh_fors_component_collision P pp sk a
    (shrincs_slh_fors_index indices j) (tnth fs j).1 (tnth fs j).2 hsize.
  have hj' : ((tnth fs j).1, ((tnth fs j).2 : seq (slh_N P))) <>
      (shrincs_slh_fors_secret P pp sk a (shrincs_slh_fors_index indices j),
       (shrincs_slh_fors_auth P pp sk a (shrincs_slh_fors_index indices j) :
         seq (slh_N P))).
  { move=> he.
    apply: hj.
    case: (tnth fs j) he => s t he.
    injection he as h1 h2.
    rewrite h1.
    congr (_, _).
    apply: val_inj.
    exact: h2. }
  exact: hcol hj' hroot'.
- (* Different roots with the same compression. *)
  left.
  split.
  + by move/negbT: hroots => /eqP.
  + exact: hrec.
Qed.

End ForsSignature.

(* ------------------------------------------------------------------ *)
(** ** Collisions of the tweakable hash *)

(** A collision of the public hash at one tweak: unequal messages with equal
    images. Every model collision above is one at the tweakable hash. *)
Definition slh_th_collision (pp : bytes 16) (t : tweak) (m m' : seq UInt8) :
    Prop :=
  m <> m' /\ Th pp t m = Th pp t m'.

Lemma slh_cat_tval_inj (l r l' r' : bytes 16) :
  tval l ++ tval r = tval l' ++ tval r' -> l = l' /\ r = r'.
Proof.
move=> he.
have /eqP := he.
rewrite eqseq_cat.
- by rewrite !size_tuple.
- move/andP => [/eqP h1 /eqP h2].
  by split; apply: val_inj.
Qed.

Lemma slh_flatten_tval_inj (xs ys : seq (bytes 16)) :
  flatten [seq tval x | x <- xs] = flatten [seq tval y | y <- ys] -> xs = ys.
Proof.
elim: xs ys => [|x xs ih] [|y ys] //=.
- move=> he.
  exfalso.
  have h := congr1 size he.
  move: h.
  by rewrite /= size_cat size_tuple.
- move=> he.
  exfalso.
  have h := congr1 size he.
  move: h.
  by rewrite /= size_cat size_tuple.
- move=> he.
  have /eqP := he.
  rewrite eqseq_cat.
  + by rewrite !size_tuple.
  + move/andP => [/eqP h1 /eqP h2].
    rewrite (val_inj h1).
    by rewrite (ih _ h2).
Qed.

Section TableCollisions.
Context (pp : bytes 16) (keys : shrincs_slh_secret_table)
  (a : shrincs_slh_coord).

Lemma slh_fors_leaf_collision_th index secret' :
  slh_fors_leaf_collision shrincs_slh_table pp keys a index secret' ->
  slh_fors_leaf_class (slh_fors_tweak a 0 index) /\
  slh_th_collision pp (slh_fors_tweak a 0 index) (tval (secret' : bytes 16))
    (tval (shrincs_slh_fors_secret shrincs_slh_table pp keys a index :
      bytes 16)).
Proof.
move=> [hne hh].
split; first exact: slh_fors_leaf_tweak_class.
split.
- move=> he.
  apply: hne.
  exact: val_inj he.
- rewrite -(slh_fors_leaf_hash_th pp a index secret').
  rewrite -(slh_fors_leaf_hash_th pp a index
    (shrincs_slh_fors_secret shrincs_slh_table pp keys a index)).
  exact: hh.
Qed.

Lemma slh_fors_inner_collision_th index :
  slh_fors_inner_collision shrincs_slh_table pp keys a index ->
  exists k (l r : bytes 16),
    [/\ k < slh_fors_height,
        slh_fors_inner_class (slh_fors_tweak a k.+1 (index %/ 2 ^ k.+1)) &
        slh_th_collision pp (slh_fors_tweak a k.+1 (index %/ 2 ^ k.+1))
          (tval l ++ tval r)
          (tval (shrincs_slh_fors_node shrincs_slh_table pp keys a k
                  (index %/ 2 ^ k.+1).*2 : bytes 16) ++
           tval (shrincs_slh_fors_node shrincs_slh_table pp keys a k
                  (index %/ 2 ^ k.+1).*2.+1 : bytes 16))].
Proof.
move=> [k [l [r [hk hne he]]]].
exists k, l, r.
split => //.
- apply: slh_fors_inner_tweak_class => //.
  exact: slh_fors_height_word.
- split.
  + move=> hcat.
    apply: hne.
    have [-> ->] := slh_cat_tval_inj l r _ _ hcat.
    by [].
  + rewrite -(slh_fors_inner_hash_th pp a k.+1 (index %/ 2 ^ k.+1) l r
      (ltn0Sn k)).
    rewrite -(slh_fors_inner_hash_th pp a k.+1 (index %/ 2 ^ k.+1) _ _
      (ltn0Sn k)).
    exact: he.
Qed.

Lemma slh_fors_roots_collision_th indices fs :
  slh_fors_roots_collision shrincs_slh_table pp keys a indices fs ->
  slh_fors_roots_class (slh_fors_roots_tweak a) /\
  slh_th_collision pp (slh_fors_roots_tweak a)
    (flatten [seq tval (r : bytes 16)
      | r <- slh_fors_recovered_roots shrincs_slh_table pp a indices fs])
    (flatten [seq tval (r : bytes 16)
      | r <- slh_fors_honest_roots shrincs_slh_table pp keys a]).
Proof.
move=> [hne hh].
split; first exact: slh_fors_roots_tweak_class.
split.
- move=> hcat.
  apply: hne.
  apply: val_inj.
  exact: slh_flatten_tval_inj hcat.
- rewrite -(slh_fors_roots_hash_th pp a _ (size_tuple _)).
  rewrite -(slh_fors_roots_hash_th pp a _ (size_tuple _)).
  exact: hh.
Qed.

End TableCollisions.
