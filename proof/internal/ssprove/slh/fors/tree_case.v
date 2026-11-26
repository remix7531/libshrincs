(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.tree_case

    Where a tree-class collision of an accepted forgery sits: if the first
    inconsistent hash call of the hypertree is at a tree-class address, it is
    the call of an inner XMSS node whose index lies in the tree of its height. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss model.hypertree bridge.table games
  wots.classes wots.schedule hypertree.layer hypertree.classify
  hypertree.forgery.
From Shrincs.internal.ssprove.slh.sampling Require Import th_form.

#[local] Open Scope nat_scope.

Lemma ohead_mem (T : eqType) (s : seq T) j : ohead s = Some j -> j \in s.
Proof. by case: s => //= x s [<-]; rewrite in_cons eqxx. Qed.

Definition slh_case_ad (c : option (slh_case shrincs_slh_table)) :
    shrincs_slh_address :=
  match c with
  | Some (CaseColl a _ _) => a
  | Some (CasePre a _ _) => a
  | None => (0, 0, 0, 0, 0, 0)
  end.

Section TreeCase.
Context (pp : bytes 16) (keys : shrincs_slh_secret_table).

Local Abbreviation node := (shrincs_slh_xmss_node shrincs_slh_table pp keys).

(** A tree-class collision is at an inner node of the tree of its height. *)
Definition slh_tree_shape (ad : shrincs_slh_address) (y : seq (bytes 16)) :
    Prop :=
  exists l t k h p, [/\ k < 2 ^ slh_xmss_height, 0 < h <= slh_xmss_height,
    p %/ 2 ^ (slh_xmss_height - h) = 0,
    ad = shrincs_slh_xmss_address (l, t, k) h p &
    y = [:: node (l, t, k) h.-1 p.*2; node (l, t, k) h.-1 p.*2.+1]].

Lemma slh_merkle_case_tree (l t k : nat) (wl : bytes 16)
    (auth : seq (bytes 16)) ad (x y : seq (bytes 16)) :
  k < 2 ^ slh_xmss_height ->
  @shrincs_slh_merkle_case shrincs_slh_table pp keys l t k wl auth =
    Some (@CaseColl shrincs_slh_table ad x y) ->
  slh_tree_shape ad y.
Proof.
move=> hk.
rewrite /shrincs_slh_merkle_case.
case hs: (ohead _) => [j|] //.
case=> <- _ <-.
have hj : j \in iota 0 slh_xmss_height.
{ have hm := ohead_mem _ _ _ hs.
  by move: hm; rewrite mem_filter => /andP [_ h]. }
move: hj; rewrite mem_iota add0n => /andP [_ hj].
exists l, t, k, j.+1, (k %/ 2 ^ j.+1); split => //.
- rewrite -divnMA -expnD.
  have -> : j.+1 + (slh_xmss_height - j.+1) = slh_xmss_height
    by rewrite subnKC.
  by rewrite divn_small.
Qed.

Lemma slh_chain_case_addr (a : shrincs_slh_coord) (M m : bytes 16)
    (s : shrincs_slh_wots_signature shrincs_slh_table) ad (x y : seq (bytes 16)) :
  @shrincs_slh_chain_case shrincs_slh_table pp keys a M m s =
    Some (@CaseColl shrincs_slh_table ad x y) ->
  exists i j, ad = shrincs_slh_wots_hash_address a i j.
Proof.
rewrite /shrincs_slh_chain_case.
case: (ohead _) => [i|] //.
case: (chain_extractc _ _ _ _ _ _ _ _ _ _ _) => [k u v|] //.
by case=> <- _ _; exists i, k.
Qed.

Lemma slh_layer_case_tree (l t k : nat) (M m : bytes 16)
    (c : shrincs_slh_xmss_signature shrincs_slh_table) ad (x y : seq (bytes 16)) :
  k < 2 ^ slh_xmss_height ->
  @shrincs_slh_layer_case shrincs_slh_table pp keys l t k M m c =
    Some (@CaseColl shrincs_slh_table ad x y) ->
  slh_tree_class (slh_th_tweak ad) ->
  slh_tree_shape ad y.
Proof.
move=> hk.
rewrite /shrincs_slh_layer_case.
cbv zeta.
case: ifP => h1.
- move=> hm _.
  have h := slh_merkle_case_tree l t k _ _ _ _ _ hk hm.
  exact h.
- case: ifP => h2.
  + move=> hcc hc.
    have e := congr1 slh_case_ad hcc.
    rewrite /= in e.
    rewrite -e in hc.
    have : slh_tree_class (slh_th_tweak (shrincs_slh_wots_pk_address (l, t, k))) = false by [].
    by rewrite hc.
  + case: ifP => h3 //.
    move=> hcase hc.
    have [i [j e]] := slh_chain_case_addr _ _ _ _ _ _ _ hcase.
    have : slh_tree_class
        (slh_th_tweak (shrincs_slh_wots_hash_address (l, t, k) i j)) = false
      by [].
    by rewrite -e hc.
Qed.

Lemma slh_ht_case_tree M0 (sg : seq (shrincs_slh_xmss_signature shrincs_slh_table)) :
  forall layer index (m : bytes 16) ad (x y : seq (bytes 16)),
  @shrincs_slh_ht_case shrincs_slh_table pp keys M0 layer index m sg =
    Some (@CaseColl shrincs_slh_table ad x y) ->
  slh_tree_class (slh_th_tweak ad) ->
  slh_tree_shape ad y.
Proof.
elim: sg => [|c rest ih] layer index m ad x y //.
cbn [shrincs_slh_ht_case].
case hr: (@shrincs_slh_ht_case shrincs_slh_table pp keys M0 _ _ _ rest) => [cs|].
- move=> [e].
  rewrite e in hr.
  exact: (ih _ _ _ ad x y hr).
- move=> hl hc.
  have hk : (shrincs_slh_layer_coord layer index).2 < 2 ^ slh_xmss_height.
  { by rewrite /shrincs_slh_layer_coord /=; apply: ltn_pmod; rewrite expn_gt0. }
  exact: (slh_layer_case_tree _ _ _ _ _ _ _ _ _ hk hl hc).
Qed.

End TreeCase.
