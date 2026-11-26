(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.nodes

    The inner nodes of a binary tree of height [H] rooted at index [i], as
    pairs of height and index in the order in which a bottom-up program calls
    them. The membership, freshness and size lemmas are shared by the FORS
    and the XMSS trees of the tree-class hop. *)

From Shrincs.internal.ssprove.lib Require Import prelude.

#[local] Open Scope nat_scope.

Fixpoint slh_node_ids (H : nat) : nat -> seq (nat * nat) :=
  match H with
  | 0 => fun _ => [::]
  | H'.+1 => fun i =>
      slh_node_ids H' i.*2 ++ slh_node_ids H' i.*2.+1 ++ [:: (H'.+1, i)]
  end.

Lemma slh_half_iff x i : (x %/ 2 = i) <-> (x = i.*2 \/ x = i.*2.+1).
Proof.
rewrite -!muln2.
split.
- move=> <-.
  have h1 := divn_eq x 2.
  have h2 : x %% 2 < 2 := ltn_pmod x (isT : 0 < 2).
  case: (x %% 2) h1 h2 => [|[|k]] h1 h2.
  + by left; rewrite {1}h1 addn0.
  + by right; rewrite {1}h1 addn1.
  + by rewrite !ltnS in h2.
- case=> ->.
  + by rewrite mulnK.
  + by rewrite -addn1 divnMDl // divn_small // addn0.
Qed.

Lemma slh_half_eq x i :
  (x %/ 2 == i) = orb (x == i.*2) (x == i.*2.+1).
Proof.
apply/eqP/orP => [h|[/eqP h|/eqP h]].
- have [h1|h1] := proj1 (slh_half_iff x i) h.
  + by left; apply/eqP.
  + by right; apply/eqP.
- by apply/(proj2 (slh_half_iff x i)); left.
- by apply/(proj2 (slh_half_iff x i)); right.
Qed.

Lemma slh_node_ids_mem H :
  forall i h p,
  ((h, p) \in slh_node_ids H i) =
  andb (andb (0 < h) (h <= H)) (p %/ 2 ^ (H - h) == i).
Proof.
elim: H => [|H ih] i h p.
- by case: h.
- rewrite /= !mem_cat mem_seq1 !ih xpair_eqE.
  case: (leqP h H) => hH.
  + have e : H.+1 - h = (H - h).+1 by rewrite subSn.
    rewrite e expnS mulnC divnMA slh_half_eq.
    have -> : (h == H.+1) = false by apply/negbTE; rewrite neq_ltn ltnS hH.
    rewrite (leqW hH).
    by case: (0 < h) => //=; rewrite orbF.
  + rewrite !andbF /=.
    case: (h =P H.+1) => [->|hne].
    * by rewrite subnn expn0 divn1 leqnn.
    * have -> : (h <= H.+1) = false.
      { by apply/negbTE; rewrite -ltnNge ltn_neqAle; apply/andP; split;
          [apply/eqP; move/esym|]. }
      by rewrite andbF.
Qed.

Lemma slh_node_ids_uniq H : forall i, uniq (slh_node_ids H i).
Proof.
elim: H => [|H ih] i //=.
rewrite !cat_uniq !ih /= andbT.
apply/andP; split.
- apply/hasPn => x hx.
  case: x hx => h p.
  rewrite mem_cat mem_seq1 => /orP [hr|ht].
  + apply/negP => hl.
    move: hr hl; rewrite !slh_node_ids_mem =>
      /andP [_ /eqP hr] /andP [_ /eqP hl].
    have := hr.
    rewrite hl.
    move=> he.
    have h2 : i.*2 < i.*2 by rewrite {2}he.
    by move: h2; rewrite ltnn.
  + move/eqP: ht => [-> ->].
    rewrite slh_node_ids_mem.
    by rewrite ltnn !andbF.
- rewrite orbF slh_node_ids_mem.
  by rewrite ltnn !andbF.
Qed.

Lemma slh_node_ids_size H :
  forall i, (size (slh_node_ids H i)).+1 = 2 ^ H.
Proof.
elim: H => [|H ih] i //=.
rewrite !size_cat /= expnS mul2n.
have h1 := ih i.*2.
have h2 := ih i.*2.+1.
rewrite -[(2 ^ H).*2]addnn -{1}h1 -h2.
by rewrite addn1 addSn.
Qed.
