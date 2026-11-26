(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.tree

    The FORS part of the first inconsistent node. A forged authentication
    path that recovers the honest root, with a different leaf or a different
    sibling somewhere, meets the honest path at a hash step with different
    inputs and equal output. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.merkle model.fors.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Section SiblingFold.
Context (N : eqType) (step : nat -> N -> N -> N).

Definition sibling_fold (d : N) (s : seq N) (x : N) (j n : nat) : N :=
  foldl (fun st i => step i st (nth d s i)) x (iota j n).

(** Two folds with unequal starting states or unequal siblings that end in
    one state agree at some step on its output while differing on its
    inputs. *)
Lemma sibling_fold_collision d d' s s' n j x x' :
  [|| x != x' | has (fun i => nth d s i != nth d' s' i) (iota j n)] ->
  sibling_fold d s x j n = sibling_fold d' s' x' j n ->
  exists k,
    [/\ k < n,
        (sibling_fold d s x j k, nth d s (j + k)) !=
          (sibling_fold d' s' x' j k, nth d' s' (j + k)) &
        step (j + k) (sibling_fold d s x j k) (nth d s (j + k)) =
          step (j + k) (sibling_fold d' s' x' j k) (nth d' s' (j + k))].
Proof.
have hS : forall d s x j n, sibling_fold d s x j n.+1 =
    sibling_fold d s (step j x (nth d s j)) j.+1 n by [].
elim: n j x x' => [|n ih] j x x'.
- (* No step: equal ends contradict unequal starts. *)
  rewrite orbF /sibling_fold /= => hne he.
  by move: hne; rewrite he eqxx.
- move=> hdiff he.
  rewrite !hS in he.
  case hin : ((x, nth d s j) == (x', nth d' s' j)).
  + (* Equal inputs at this step: the difference lies in later siblings. *)
    move/eqP: hin => [hx hn].
    subst x'.
    have hh : has (fun i => nth d s i != nth d' s' i) (iota j.+1 n).
    { move: hdiff.
      rewrite eqxx /= hn eqxx /=.
      by []. }
    have hy : step j x (nth d' s' j) = step j x (nth d s j) by rewrite hn.
    rewrite -hy in he.
    have [k [hk hne heq]] := ih j.+1 _ _ (introT orP (or_intror hh)) he.
    exists k.+1.
    rewrite !hS hn.
    split; first by [].
    * by rewrite addnS -addSn.
    * by rewrite addnS -addSn.
  + (* Unequal inputs: collide here or continue with unequal states. *)
    have hne : (x, nth d s j) != (x', nth d' s' j) by rewrite hin.
    case hst : (step j x (nth d s j) == step j x' (nth d' s' j)).
    * exists 0.
      rewrite /sibling_fold /= addn0.
      split; [by [] | exact: hne | exact: (eqP hst)].
    * have hyne : step j x (nth d s j) != step j x' (nth d' s' j)
        by rewrite hst.
      have [k [hk hne' heq]] := ih j.+1 _ _ (introT orP (or_introl hyne)) he.
      exists k.+1.
      rewrite !hS.
      split; first by [].
      -- by rewrite addnS -addSn.
      -- by rewrite addnS -addSn.
Qed.

End SiblingFold.

Unset Implicit Arguments.

Section MerkleCollision.
Context {N : eqType} (leaf : nat -> N) (hash : nat -> nat -> N -> N -> N).

(** The ordered hash inputs of an authentication step. *)
Definition merkle_inputs (index j : nat) (state sibling : N) : N * N :=
  if odd (index %/ 2 ^ j) then (sibling, state) else (state, sibling).

Lemma merkle_inputs_inj index j st sib st' sib' :
  merkle_inputs index j st sib = merkle_inputs index j st' sib' ->
  (st, sib) = (st', sib').
Proof.
rewrite /merkle_inputs.
case: (odd _); by case=> -> ->.
Qed.

(** The honest inputs of the step above node [k] on the path of [index] are
    the two children of the parent. *)
Lemma merkle_inputs_node k index :
  merkle_inputs index k (shrincs_slh_node leaf hash k (index %/ 2 ^ k))
    (shrincs_slh_node leaf hash k (shrincs_slh_sibling (index %/ 2 ^ k))) =
  (shrincs_slh_node leaf hash k (index %/ 2 ^ k.+1).*2,
   shrincs_slh_node leaf hash k (index %/ 2 ^ k.+1).*2.+1).
Proof.
have hd : index %/ 2 ^ k.+1 = (index %/ 2 ^ k)./2 by rewrite expnSr divnMA divn2.
rewrite hd /merkle_inputs.
set i := index %/ 2 ^ k.
have hi := odd_double_half i.
rewrite /shrincs_slh_sibling.
case ho: (odd i) hi => /= hi.
- (* The path node is the right child. *)
  set d := i./2.*2 in hi *.
  have e1 : i.-1 = d by rewrite -hi add1n.
  rewrite e1.
  congr (_, _).
  by rewrite /d -{1}hi add1n.
- (* The path node is the left child. *)
  set d := i./2.*2 in hi *.
  have e1 : i = d by rewrite -[LHS]hi add0n.
  rewrite e1.
  by rewrite -e1.
Qed.

(** A forged leaf and authentication path that recover the honest root meet
    the honest path at a hash step: the forged inputs differ from the two
    honest children but hash to the honest parent. *)
Lemma merkle_forged_collision height index leaf' auth' :
  size auth' = height ->
  [|| leaf' != leaf index
    | auth' != shrincs_slh_auth leaf hash height index] ->
  shrincs_slh_merkle_recover hash height index auth' leaf' =
    shrincs_slh_node leaf hash height (index %/ 2 ^ height) ->
  exists k l r,
    [/\ k < height,
        (l, r) != (shrincs_slh_node leaf hash k (index %/ 2 ^ k.+1).*2,
                   shrincs_slh_node leaf hash k (index %/ 2 ^ k.+1).*2.+1) &
        hash k.+1 (index %/ 2 ^ k.+1) l r =
          shrincs_slh_node leaf hash k.+1 (index %/ 2 ^ k.+1)].
Proof.
move=> hs hdiff hrec.
pose auth0 := shrincs_slh_auth leaf hash height index.
have hsize : size auth0 = height by apply: shrincs_slh_auth_length.
pose mstep := fun j st sib =>
  hash j.+1 (index %/ 2 ^ j.+1) (merkle_inputs index j st sib).1
    (merkle_inputs index j st sib).2.
have hstep : forall d (s : seq N) st j,
    shrincs_slh_merkle_step hash index s d st j = mstep j st (nth d s j).
{ move=> d0 s0 st j.
  rewrite /shrincs_slh_merkle_step /mstep /merkle_inputs.
  by case: (odd _). }
have hfold : forall (s : seq N) x,
    shrincs_slh_merkle_recover hash height index s x =
    sibling_fold mstep x s x 0 height.
{ move=> s0 x.
  rewrite /shrincs_slh_merkle_recover /sibling_fold.
  congr (foldl _ _ _).
  apply: boolp.funext => st.
  apply: boolp.funext => j.
  exact: hstep. }
have hhon := shrincs_slh_merkle_correct leaf hash height index.
rewrite -hhon !hfold in hrec.
have hdiff' : [|| leaf' != leaf index
  | has (fun i => nth leaf' auth' i != nth (leaf index) auth0 i)
      (iota 0 height)].
{ case hl: (leaf' != leaf index) => //=.
  move/negbT: hl; rewrite negbK => /eqP hl.
  rewrite -/auth0 in hdiff hrec.
  case hh: (has _ _) => //.
  exfalso.
  have hall := hasPn (negbT hh).
  move: hdiff; rewrite hl eqxx /= => /negP; apply.
  apply/eqP.
  apply: (@eq_from_nth _ leaf' auth' auth0); first by rewrite hs hsize.
  move=> i hi.
  rewrite hs in hi.
  have := hall i.
  rewrite mem_iota add0n hi /= => /(_ isT).
  rewrite negbK => /eqP he.
  rewrite he.
  symmetry.
  apply: set_nth_default.
  by rewrite hsize. }
(* The folds meet at a step with equal output and unequal inputs. *)
have [k [hk hne heq]] := sibling_fold_collision hdiff' hrec.
have hk' : k <= height by exact: ltnW.
rewrite add0n in hne heq.
have hst := @shrincs_slh_merkle_fold _ leaf hash height index (leaf index) k hk'.
have hsb := @shrincs_slh_auth_nth _ leaf hash (leaf index) height index k hk.
have hst' : sibling_fold mstep (leaf index) auth0 (leaf index) 0 k =
    shrincs_slh_node leaf hash k (index %/ 2 ^ k).
{ rewrite -[RHS]hst /sibling_fold.
  congr (foldl _ _ _).
  apply: boolp.funext => st.
  apply: boolp.funext => j.
  by rewrite hstep. }
rewrite hst' hsb in hne heq.
have hin := merkle_inputs_node k index.
exists k,
  (merkle_inputs index k (sibling_fold mstep leaf' auth' leaf' 0 k)
    (nth leaf' auth' k)).1,
  (merkle_inputs index k (sibling_fold mstep leaf' auth' leaf' 0 k)
    (nth leaf' auth' k)).2.
split; first exact: hk.
- (* The forged inputs differ from the honest children. *)
  rewrite -hin.
  move: hne.
  apply: contra => /eqP he.
  have he' : merkle_inputs index k
      (sibling_fold mstep leaf' auth' leaf' 0 k) (nth leaf' auth' k) =
    merkle_inputs index k (shrincs_slh_node leaf hash k (index %/ 2 ^ k))
      (shrincs_slh_node leaf hash k (shrincs_slh_sibling (index %/ 2 ^ k))).
  { rewrite -he.
    by case: (merkle_inputs _ _ _ _). }
  apply/eqP.
  exact: merkle_inputs_inj he'.
- (* Both input pairs hash to the honest parent. *)
  have := heq.
  rewrite /mstep => ->.
  rewrite hin /=.
  by [].
Qed.
End MerkleCollision.

Section ForsComponent.
Context (P : slh_params) (pp : slh_PP P) (sk : slh_Key P)
  (a : shrincs_slh_coord).

(** Unequal secrets that give the honest leaf: a leaf-image collision, the
    leaf-consistency event of the q7 hop. *)
Definition slh_fors_leaf_collision index secret' : Prop :=
  secret' <> shrincs_slh_fors_secret P pp sk a index /\
  slh_hash P pp (shrincs_slh_fors_address a 0 index) [:: secret'] =
  shrincs_slh_fors_leaf P pp sk a index.

(** Different inputs with the honest output at an inner node of positive
    height, on the path of [index]: the event of the tree-class hop. *)
Definition slh_fors_inner_collision index : Prop :=
  exists k l r,
    [/\ k < slh_fors_height,
        [:: l; r] <>
          [:: shrincs_slh_fors_node P pp sk a k (index %/ 2 ^ k.+1).*2;
              shrincs_slh_fors_node P pp sk a k (index %/ 2 ^ k.+1).*2.+1] &
        slh_hash P pp (shrincs_slh_fors_address a k.+1 (index %/ 2 ^ k.+1))
          [:: l; r] =
        shrincs_slh_fors_node P pp sk a k.+1 (index %/ 2 ^ k.+1)].

(** A forged FORS component for the flat leaf [index] that recovers the
    honest root of its tree, yet differs from the honest component, is a
    leaf collision or an inner node collision. *)
Lemma slh_fors_component_collision index secret' auth' :
  size auth' = slh_fors_height ->
  (secret', auth') <>
    (shrincs_slh_fors_secret P pp sk a index,
     shrincs_slh_fors_auth P pp sk a index : seq (slh_N P)) ->
  shrincs_slh_merkle_recover (shrincs_slh_fors_hash P pp a) slh_fors_height
    index auth'
    (slh_hash P pp (shrincs_slh_fors_address a 0 index) [:: secret']) =
    shrincs_slh_fors_node P pp sk a slh_fors_height
      (index %/ 2 ^ slh_fors_height) ->
  slh_fors_leaf_collision index secret' \/ slh_fors_inner_collision index.
Proof.
move=> hs hne hrec.
have hmk := @merkle_forged_collision (slh_N P) (shrincs_slh_fors_leaf P pp sk a)
  (shrincs_slh_fors_hash P pp a) slh_fors_height index.
have hmain : forall k l r,
    [/\ k < slh_fors_height,
        (l, r) != (shrincs_slh_fors_node P pp sk a k (index %/ 2 ^ k.+1).*2,
                   shrincs_slh_fors_node P pp sk a k (index %/ 2 ^ k.+1).*2.+1) &
        shrincs_slh_fors_hash P pp a k.+1 (index %/ 2 ^ k.+1) l r =
          shrincs_slh_fors_node P pp sk a k.+1 (index %/ 2 ^ k.+1)] ->
    exists k l r,
      [/\ k < slh_fors_height,
          [:: l; r] <>
            [:: shrincs_slh_fors_node P pp sk a k (index %/ 2 ^ k.+1).*2;
                shrincs_slh_fors_node P pp sk a k (index %/ 2 ^ k.+1).*2.+1] &
          slh_hash P pp (shrincs_slh_fors_address a k.+1 (index %/ 2 ^ k.+1))
            [:: l; r] = shrincs_slh_fors_node P pp sk a k.+1 (index %/ 2 ^ k.+1)].
{ move=> k l r [hk hn he].
  exists k, l, r.
  split => //.
  move/eqP: hn => hn he'.
  apply: hn.
  by case: he' => -> ->. }
case hl: (slh_hash P pp (shrincs_slh_fors_address a 0 index) [:: secret'] ==
    shrincs_slh_fors_leaf P pp sk a index).
- case hs': (secret' == shrincs_slh_fors_secret P pp sk a index).
  + (* Same secret and leaf: the authentication path differs. *)
    right.
    have hdiff : ((slh_hash P pp (shrincs_slh_fors_address a 0 index)
        [:: secret'] != shrincs_slh_fors_leaf P pp sk a index) ||
      (auth' != shrincs_slh_auth (shrincs_slh_fors_leaf P pp sk a)
        (shrincs_slh_fors_hash P pp a) slh_fors_height index))%B.
    { rewrite hl /=.
      apply/negP => /negPn/eqP hae.
      apply: hne.
      move: hae => /eqP; rewrite negbK => /eqP hae'.
      rewrite (eqP hs') hae'.
      by []. }
    have [k [l [r h3]]] := hmk _ auth' hs hdiff hrec.
    exact: hmain h3.
  + (* A different secret with the honest leaf. *)
    left.
    split; first by move/eqP: hs'; apply: contra_not => h; rewrite h; exact/eqP.
    exact: (eqP hl).
- (* A different leaf: collide at an inner node. *)
  right.
  have hdiff : ((slh_hash P pp (shrincs_slh_fors_address a 0 index)
      [:: secret'] != shrincs_slh_fors_leaf P pp sk a index) ||
    (auth' != shrincs_slh_auth (shrincs_slh_fors_leaf P pp sk a)
      (shrincs_slh_fors_hash P pp a) slh_fors_height index))%B.
  { by rewrite hl. }
  have [k [l [r h3]]] := hmk _ auth' hs hdiff hrec.
  exact: hmain h3.
Qed.

End ForsComponent.
