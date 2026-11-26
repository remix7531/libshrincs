(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.totality

    After the compression hop [q6] and the union tree hop [q4] have removed
    their events, a forgery that is not in the WOTS case has no inconsistent
    hypertree call at all: the classifier of the hypertree returns nothing,
    so the forged message of the lowest layer is the honest FORS public key.
    This is the entry of the FORS branch. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss model.hypertree model.signature
  bridge.table bridge.model games wots.classes wots.schedule wots.universe
  wots.pk_hop hypertree.layer hypertree.classify hypertree.forgery
  fors.nodes fors.xmss_universe fors.tree_hop fors.tree_case fors.tree_mem
  fors.tree_fresh fors.tree_wit fors.tree_hop_ok fors.branch fors.roots fors.leaf_hop.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  th_form filter hop.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

#[local] Open Scope nat_scope.

(** A tree-class collision of the forgery classifier has the shape of an
    inner node of an XMSS tree. *)
Lemma slh_forgery_case_tree keys pk cm sg ad (x y : seq (bytes 16)) :
  @shrincs_slh_forgery_case keys pk cm sg =
    Some (@CaseColl shrincs_slh_table ad x y) ->
  slh_tree_class (slh_th_tweak ad) ->
  slh_tree_shape pk.1 keys ad y.
Proof.
rewrite /shrincs_slh_forgery_case.
case hs: (size cm.1 <= 255) => //.
cbv zeta.
case hc: ((size sg == SPHX_SIGNATURE_SIZE) && _) => //.
case hd: (slh_dsa_digest_message _ _ _ _) => [[d tr] lf].
cbv iota.
move=> hcase hc'.
move: hcase hc'.
exact: (slh_ht_case_tree pk.1 keys).
Qed.

Lemma slh_xmss_message_inj a h p (x y : seq (bytes 16)) :
  size x = 2 -> size y = 2 ->
  slh_th_message (shrincs_slh_xmss_address a h p) x =
  slh_th_message (shrincs_slh_xmss_address a h p) y -> x = y.
Proof.
move=> hx hy.
move: hx hy.
case: x => [|x1 [|x2 [|x3 x]]] //.
case: y => [|y1 [|y2 [|y3 y]]] // _ _.
rewrite /slh_th_message /=.
move=> he.
have [e1 e2] := slh_cat_tval_inj _ _ _ _ he.
by rewrite e1 e2.
Qed.

Local Opaque slh_xmss_forest_inner slh_fors_forest_targets slh_tree_targets
  slh_fors_instance_count slh_xmss_trees slh_node_ids.

(** The honest call of a tree-class collision is a target of the union tree
    hop, and the checks of the witness hold. *)
Lemma slh_tree_wit_total keys pk cm sg ad (x y : seq (bytes 16)) :
  pk.2 = slh_model_root pk.1 keys ->
  slh_dsa_verify cm.2 sg cm.1 pk.1 pk.2 ->
  @shrincs_slh_forgery_case keys pk cm sg =
    Some (@CaseColl shrincs_slh_table ad x y) ->
  slh_tree_class (slh_th_tweak ad) ->
  isSome (slh_tree_wit keys pk cm sg).
Proof.
move=> hroot hver hc htree.
have hcase := shrincs_slh_forgery_case_ok hroot hver.
rewrite hc in hcase.
case: hcase => hne hsz hhash hhon.
have hshape := slh_forgery_case_tree _ _ _ _ _ _ _ hc htree.
case: hshape => l [t [k [h [p [hk hh hp ead ey]]]]].
have hsy : size y = 2 by rewrite ey.
have hsx : size x = 2 by rewrite hsz.
subst ad y.
set ad := shrincs_slh_xmss_address (l, t, k) h p.
set y : seq (bytes 16) :=
  [:: shrincs_slh_xmss_node shrincs_slh_table pk.1 keys (l, t, k) h.-1 p.*2;
      shrincs_slh_xmss_node shrincs_slh_table pk.1 keys (l, t, k) h.-1 p.*2.+1].
(* the honest call is an XMSS node call of a tree of the virtual hypertree *)
have [hl ht] : l < slh_layer_count /\ t < slh_layer_trees l.
{ case: hhon =>
    [[l' [t' [k' [i [j [hco hi hj ec ew]]]]]]
    |[[l' [t' [k']]]
    |[l' [t' [k' [h' [p' [hco h0 h9 ec ew]]]]]]]].
  - exfalso.
    have := congr1 (fun a : shrincs_slh_address => a.1.1.1.2) ec.
    by [].
  - case=> hco ec ew.
    exfalso.
    have := congr1 (fun a : shrincs_slh_address => a.1.1.1.2) ec.
    by [].
  - have e1 := congr1 (fun a : shrincs_slh_address => a.1.1.1.1.1) ec.
    have e2 := congr1 (fun a : shrincs_slh_address => a.1.1.1.1.2) ec.
    rewrite /= in e1 e2.
    move/and3P: hco => [a1 a2 a3].
    by rewrite e1 e2. }
have hmem : hcall_trace ad y \in slh_tree_targets pk.1 keys.
{ rewrite slh_tree_targets_eq mem_cat.
  have hin := slh_xmss_inner_in pk.1 keys l t k h p hl ht hh hp.
  apply/orP; left.
  exact: hin. }
have hcond : [&& slh_hash_tag ad, slh_tree_class (slh_th_tweak ad),
    hcall_trace ad y \in slh_tree_targets pk.1 keys,
    slh_th_message ad x != slh_th_message ad y &
    shrincs_slh_sha256_hash pk.1 ad x == shrincs_slh_sha256_hash pk.1 ad y].
{ apply/and5P; split => //.
  - apply/negP => /eqP hm.
    move/negP: hne; apply.
    apply/eqP.
    move: hm.
    exact: (slh_xmss_message_inj _ _ _ _ _ hsx hsy).
  - by apply/eqP. }
rewrite /slh_tree_wit hc /slh_tree_check.
by rewrite hcond.
Qed.

(** After [q6] and [q4], a forgery that is not in the WOTS case has no
    inconsistent hypertree call: it is in the FORS case. *)
Lemma slh_k1_fors_case keys pk cm sg :
  pk.2 = slh_model_root pk.1 keys ->
  slh_dsa_verify cm.2 sg cm.1 pk.1 pk.2 ->
  slh_k1 keys pk cm sg ->
  ~~ slh_wots_case keys pk cm sg ->
  shrincs_slh_forgery_case keys pk cm sg = None.
Proof.
move=> hroot hver hk hw.
move: hk; rewrite /slh_k1 /slh_hybrid /=.
case/andP => hk1 hk2.
have hcase := shrincs_slh_forgery_case_ok hroot hver.
case hc: (shrincs_slh_forgery_case keys pk cm sg) => [[ad x y|ad x y]|] //.
- (* a collision at some address *)
  exfalso.
  rewrite hc in hcase.
  case: hcase => hne hsz hhash hhon.
  have hw' : ~~ slh_wots_hash_class (slh_th_tweak ad).
  { by move: hw; rewrite /slh_wots_case hc. }
  case: hhon =>
    [[l [t [k [i [j [hco hi hj ec ew]]]]]]
    |[[l [t [k [hco ec ew]]]]
    |[l [t [k [h [p [hco h0 h9 ec ew]]]]]]]].
  + by move: hw'; rewrite ec.
  + move: hk1; rewrite /pk_wit hc.
    by rewrite ec.
  + apply: (negP hk2).
    apply: (slh_tree_wit_total keys pk cm sg ad x y hroot hver hc).
    by rewrite ec.
- (* a preimage *)
  exfalso.
  by move: hw; rewrite /slh_wots_case hc.
Qed.
