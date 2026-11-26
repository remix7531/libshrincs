(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.wots.classes

    Stateless hash tweaks and their static target classes. The address type
    selects the class before the public seed exists. WOTS-TW chain steps are
    type 0 and WOTS-TW compressions are type 1. The tree class is type 2, or
    type 3 with a positive height field, so FORS leaves (type 3, height zero)
    stay outside it. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape hash.
From Shrincs.internal.ssprove.slh Require Import params.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.

Definition slh_wots_hash_tweak (a : shrincs_slh_coord) (chain step : nat) :
    tweak :=
  tweak_of (WotsTwHash (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)
    (uint U32 chain) (uint U32 step)).

Definition slh_wots_pk_tweak (a : shrincs_slh_coord) : tweak :=
  tweak_of (WotsTwPk (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2)).

Definition slh_xmss_tweak (a : shrincs_slh_coord) (height index : nat) :
    tweak :=
  tweak_of (XmssTree (uint U8 a.1.1) (uint U64 a.1.2)
    (uint U32 height) (uint U32 index)).

Lemma slh_wots_hash_tweak_class a chain step :
  slh_wots_hash_class (slh_wots_hash_tweak a chain step).
Proof. by []. Qed.

Lemma slh_wots_pk_tweak_class a : slh_wots_pk_class (slh_wots_pk_tweak a).
Proof. by []. Qed.

Lemma slh_xmss_tweak_class a height index :
  slh_tree_class (slh_xmss_tweak a height index).
Proof. by rewrite /slh_tree_class /slh_xmss_tweak /= eqxx. Qed.

(** The classes are pairwise disjoint. *)
Lemma slh_wots_hash_class_not_pk t :
  slh_wots_hash_class t -> ~~ slh_wots_pk_class t.
Proof.
rewrite /slh_wots_hash_class /slh_wots_pk_class => /eqP ->.
by apply/negP => /eqP.
Qed.

Lemma slh_wots_hash_class_not_tree t :
  slh_wots_hash_class t -> ~~ slh_tree_class t.
Proof.
rewrite /slh_wots_hash_class /slh_tree_class => /eqP ->.
by apply/negP => /orP [/eqP|/andP [/eqP]].
Qed.

Lemma slh_wots_pk_class_not_tree t :
  slh_wots_pk_class t -> ~~ slh_tree_class t.
Proof.
rewrite /slh_wots_pk_class /slh_tree_class => /eqP ->.
by apply/negP => /orP [/eqP|/andP [/eqP]].
Qed.

(** Words below the field width encode injectively. *)
Lemma slh_uint_inj (ws : wsize) (i j : nat) :
  (Z.of_nat i < wbase ws)%Z -> (Z.of_nat j < wbase ws)%Z ->
  uint ws i = uint ws j -> i = j.
Proof.
move=> hi hj /(congr1 (@wunsigned ws)).
rewrite /uint !wunsigned_repr_small; try by split; [exact: Znat.Nat2Z.is_nonneg|].
exact: Znat.Nat2Z.inj.
Qed.

Definition slh_coord_wf (a : shrincs_slh_coord) : Prop :=
  (Z.of_nat a.1.1 < wbase U8)%Z /\ (Z.of_nat a.1.2 < wbase U64)%Z /\
  (Z.of_nat a.2 < wbase U32)%Z.

Lemma slh_wots_hash_tweak_inj a a' chain chain' step step' :
  slh_coord_wf a -> slh_coord_wf a' ->
  (Z.of_nat chain < wbase U32)%Z -> (Z.of_nat chain' < wbase U32)%Z ->
  (Z.of_nat step < wbase U32)%Z -> (Z.of_nat step' < wbase U32)%Z ->
  slh_wots_hash_tweak a chain step = slh_wots_hash_tweak a' chain' step' ->
  (a, chain, step) = (a', chain', step').
Proof.
case: a => [[l t] k]; case: a' => [[l' t'] k'].
move=> [/= hl [ht hk]] [/= hl' [ht' hk']] hc hc' hs hs'.
rewrite /slh_wots_hash_tweak /tweak_of.
move=> h.
have el := congr1 (fun t : tweak => t.1.1.1.1.1) h.
have et := congr1 (fun t : tweak => t.1.1.1.1.2) h.
have ek := congr1 (fun t : tweak => t.1.1.2) h.
have ec := congr1 (fun t : tweak => t.1.2) h.
have es := congr1 (fun t : tweak => t.2) h.
have := slh_uint_inj U8 _ _ hl hl' el.
have := slh_uint_inj U64 _ _ ht ht' et.
have := slh_uint_inj U32 _ _ hk hk' ek.
have := slh_uint_inj U32 _ _ hc hc' ec.
have := slh_uint_inj U32 _ _ hs hs' es.
by move=> -> -> -> -> ->.
Qed.
