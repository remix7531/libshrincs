(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.hypertree.classify

    First inconsistent node of a forged hypertree signature. If the layers
    recover the honest top node, then either an honest hash call collides
    ([CaseColl], [CasePre]) or the forged message of the lowest layer equals
    the honest message there, i.e. the honest FORS public key. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.address model.merkle
  model.wots model.xmss model.hypertree hypertree.layer wots.schedule.
From Stdlib Require Import Lia.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Section Classify.
Context (P : slh_params) (pp : slh_PP P) (sk : slh_Key P).

Local Abbreviation N := (slh_N P).

(** The honest message of the key at the combined index of a layer: the honest
    FORS public key at layer zero and the root of the tree below otherwise. *)
Definition shrincs_slh_honest_message (M0 : N) (layer index : nat) : N :=
  if layer is l.+1 then shrincs_slh_xmss_node P pp sk (l, index, 0) slh_xmss_height 0
  else M0.

Fixpoint shrincs_slh_ht_case (M0 : N) (layer index : nat) (m : N)
    (signature : seq (shrincs_slh_xmss_signature P)) : option (slh_case P) :=
  match signature with
  | [::] => None
  | c :: rest =>
      let a := shrincs_slh_layer_coord layer index in
      let m' := shrincs_slh_xmss_recover P pp a m c in
      match shrincs_slh_ht_case M0 layer.+1 (index %/ 2 ^ slh_xmss_height) m' rest
      with
      | Some cs => Some cs
      | None => shrincs_slh_layer_case pp sk a.1.1 a.1.2 a.2
          (shrincs_slh_honest_message M0 layer index) m c
      end
  end.

Lemma shrincs_slh_trees_mul layer :
  layer < slh_layer_count ->
  muln (slh_layer_trees layer) (expn 2 slh_xmss_height) =
  expn 2 (muln slh_xmss_height (slh_layer_count - layer)).
Proof.
move=> hl.
rewrite /slh_layer_trees -expnD.
congr (expn 2).
move: hl; rewrite /slh_layer_count /slh_xmss_height.
by case: layer => [|[|[|[|[|]]]]].
Qed.

Lemma shrincs_slh_index_step layer index :
  layer < slh_layer_count ->
  index < expn 2 (muln slh_xmss_height (slh_layer_count - layer)) ->
  slh_coord_ok layer (index %/ expn 2 slh_xmss_height)
    (index %% expn 2 slh_xmss_height) /\
  index %/ expn 2 slh_xmss_height <
    expn 2 (muln slh_xmss_height (slh_layer_count - layer.+1)).
Proof.
move=> hl hi.
have hm := shrincs_slh_trees_mul hl.
have hq : index %/ expn 2 slh_xmss_height < slh_layer_trees layer.
{ by rewrite ltn_divLR ?expn_gt0 // hm. }
split.
- unfold slh_coord_ok.
  apply/and3P; split; [exact: hl | exact: hq |].
  apply: ltn_pmod.
  by rewrite expn_gt0.
- have -> : expn 2 (muln slh_xmss_height (slh_layer_count - layer.+1)) =
    slh_layer_trees layer.
  { by rewrite /slh_layer_trees subnS subn1. }
  exact: hq.
Qed.

Section Spec.
Context (antichain : forall m M : N, m != M ->
  exists i : 'I_slh_chain_count,
    nat_of_ord (tnth (slh_encode P m) i) < nat_of_ord (tnth (slh_encode P M) i)).

Lemma shrincs_slh_ht_case_ok M0 signature :
  forall layer index m,
  layer + size signature <= slh_layer_count ->
  index < expn 2 (muln slh_xmss_height (slh_layer_count - layer)) ->
  shrincs_slh_layers_recover P pp layer index m signature =
    shrincs_slh_honest_message M0 (layer + size signature)
      (index %/ (2 ^ slh_xmss_height) ^ size signature) ->
  match shrincs_slh_ht_case M0 layer index m signature with
  | Some cs => slh_case_ok pp sk cs
  | None => m = shrincs_slh_honest_message M0 layer index
  end.
Proof.
elim: signature => [|c rest ih] layer index m hlen hidx hrec.
- by move: hrec; rewrite /= addn0 expn0 divn1.
- have hl : layer < slh_layer_count.
  { by apply: leq_trans hlen; rewrite /= addnS ltnS leq_addr. }
  have [hco hidx'] := shrincs_slh_index_step hl hidx.
  move: hrec; rewrite /= => hrec.
  set a := shrincs_slh_layer_coord layer index.
  set m' := shrincs_slh_xmss_recover P pp a m c.
  have h' : shrincs_slh_layers_recover P pp layer.+1
      (index %/ 2 ^ slh_xmss_height) m' rest =
    shrincs_slh_honest_message M0 (layer.+1 + size rest)
      ((index %/ 2 ^ slh_xmss_height) %/ (2 ^ slh_xmss_height) ^ size rest).
  { by rewrite hrec addSnnS -divnMA expnS mulnC. }
  have hlen' : layer.+1 + size rest <= slh_layer_count.
  { by rewrite addSnnS; exact: hlen. }
  have := ih _ _ _ hlen' hidx' h'.
  rewrite /shrincs_slh_ht_case -/shrincs_slh_ht_case -/a -/m'.
  case: (shrincs_slh_ht_case M0 layer.+1 (index %/ 2 ^ slh_xmss_height) m' rest)
    => [cs|] hcs; first exact: hcs.
  have hroot : shrincs_slh_xmss_recover P pp (a.1.1, a.1.2, a.2) m c =
      shrincs_slh_xmss_node P pp sk (a.1.1, a.1.2, a.2) slh_xmss_height
        (a.2 %/ 2 ^ slh_xmss_height).
  { have e : a.2 %/ 2 ^ slh_xmss_height = 0.
    { apply: divn_small; rewrite /a /shrincs_slh_layer_coord /=.
      by apply: ltn_pmod; rewrite expn_gt0. }
    rewrite e.
    exact: hcs. }
  exact: (@shrincs_slh_layer_case_ok P pp sk antichain a.1.1 a.1.2 a.2
    (shrincs_slh_honest_message M0 layer index) m c hco hroot).
Qed.

Lemma shrincs_slh_hypertree_case_ok M0 index m
    (signature : shrincs_slh_hypertree_signature P) :
  index < 2 ^ (slh_xmss_height * slh_layer_count) ->
  shrincs_slh_hypertree_recover P pp index m signature =
    shrincs_slh_xmss_node P pp sk (4, 0, 0) slh_xmss_height 0 ->
  match shrincs_slh_ht_case M0 0 index m signature with
  | Some cs => slh_case_ok pp sk cs
  | None => m = M0
  end.
Proof.
move=> hi hrec.
have := @shrincs_slh_ht_case_ok M0 (tval signature) 0 index m.
rewrite size_tuple.
have hz : index %/ (2 ^ slh_xmss_height) ^ slh_layer_count = 0.
{ by rewrite -expnM divn_small. }
rewrite hz.
have hidx : index < expn 2 (muln slh_xmss_height (slh_layer_count - 0)).
{ by rewrite subn0. }
move=> /(_ (leqnn _) hidx hrec).
exact.
Qed.

End Spec.
End Classify.
