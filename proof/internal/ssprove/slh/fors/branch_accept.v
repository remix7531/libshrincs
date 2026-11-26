(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.branch_accept

    The acceptance of the filter that ends the FORS branch is honest: an
    accepted forgery of the filter [slh_k4 slh_k1] (after the compression hop
    [q6], the union tree hop [q4], the classifier's FORS case, the roots hop
    [q5] and the leaf hop [q7]) is fresh, valid and carries the image of the
    honest secret on every leaf of its FORS signature. This is the side
    condition [slh_acc_honest] of the OpenPRE bound. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model
  bridge.table bridge.verify games wots.classes fors.parse fors.roots
  fors.roots_hop fors.leaf_hop fors.tree_hop_ok fors.tree_wit fors.cover
  hypertree.forgery fors.sim_final fors.branch fors.totality fors.accept_honest.
From Shrincs.internal.ssprove.slh.sampling Require Import filter hop.
From mathcomp Require Import word_ssrZ word.

#[local] Open Scope nat_scope.

(** The filter at the end of the FORS branch of the real-world ladder. *)
Definition slh_k_fors : slh_filter := slh_k4 slh_k1.

Theorem slh_acc_honest_fors : slh_acc_honest (slh_accept slh_k_fors).
Proof.
move=> [keys pk] log [cm sg] /= hroot.
rewrite /slh_accept /=.
case/andP => /andP [/andP [hvalid hnot] hver] hK.
refine (conj _ (conj hnot hvalid)).
move: hK; rewrite /slh_k_fors /slh_hybrid /=.
case/andP => hK3.
move=> hleaf.
move: hK3; case/andP => hK2.
move=> hroots.
move: hK2; case/andP => hk1 hnw.
have hnone : shrincs_slh_forgery_case keys pk cm sg = None.
{ apply: slh_k1_fors_case hroot hver hk1 _.
  by rewrite hnw. }
have [a [idx [fs [hp hrec]]]] := slh_forgery_case_none keys pk cm sg hroot hver hnone.
have hr : slh_fors_roots_wit keys pk cm sg = None.
{ by move: hroots; case: (slh_fors_roots_wit _ _ _ _). }
have hroot_eq := slh_roots_honest keys pk cm sg a idx fs hp hrec hr.
exists a, idx, fs; split => //.
move=> jj.
apply/eqP; apply: contraT => hne.
have hw := slh_tree_wit_fors keys pk cm sg a idx fs jj hp hnone
  (f_equal (fun t => tnth t jj) hroot_eq) hne.
move: hk1; rewrite /slh_k1 /slh_hybrid /=.
case/andP => _.
by rewrite hw.
Qed.
