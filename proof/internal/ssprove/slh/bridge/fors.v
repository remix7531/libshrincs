(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.fors

    The literal FORS signer evaluates ten forest-wide coordinates. Its
    bounded digest digits and authentication paths make signing total. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia.
From Shrincs Require Import spec.
From Shrincs.internal.ssprove Require Import shape fxmss.model.auth.
From Shrincs.internal.ssprove.slh Require Import bridge.nodes bridge.digest.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Definition shrincs_slh_spec_fors_index message i :=
  i * expn 2 SPHX_FORS_HEIGHT +
    nth 0 (base_2b message SPHX_FORS_HEIGHT SPHX_FORS_COUNT) i.

Lemma shrincs_slh_spec_fors_index_range message i :
  i < 10 -> (0 <= Z.of_nat (shrincs_slh_spec_fors_index message i) < 2^32)%Z.
Proof.
move/ltP=> hi.
have hd := shrincs_slh_spec_base_digit_bound message 13 10 i.
have hdZ : (Z.of_nat (nth 0%nat (base_2b message 13 10) i) < 2^13)%Z.
{ rewrite -(Z_of_nat_expn2 13).
  apply Znat.Nat2Z.inj_lt.
  exact: (elimT ltP hd). }
rewrite /shrincs_slh_spec_fors_index !addnE !mulnE
  Znat.Nat2Z.inj_add Znat.Nat2Z.inj_mul Z_of_nat_expn2.
change (0 <= Z.of_nat i * 2^13 + Z.of_nat (nth 0%nat (base_2b message 13 10) i) < 2^32)%Z.
split; lia.
Qed.

Definition shrincs_slh_spec_fors_honest_node sk pk layer tree keypair h i : Bytes 16 :=
  odflt (zeros 16) (fors_node sk (wrepr U32 i) (uint U32 h) pk layer tree keypair).

Lemma shrincs_slh_spec_fors_honest_node_eq sk pk layer tree keypair h i :
  shrincs_slh_spec_node_range h i ->
  fors_node sk (wrepr U32 i) (uint U32 h) pk layer tree keypair =
    Some (shrincs_slh_spec_fors_honest_node sk pk layer tree keypair h i).
Proof.
move=> hs.
have [node hn] := shrincs_slh_spec_fors_node_total sk pk layer tree keypair hs.
by rewrite /shrincs_slh_spec_fors_honest_node hn.
Qed.

Definition shrincs_slh_spec_fors_sibling sk pk layer tree keypair i j :=
  shrincs_slh_spec_fors_honest_node sk pk layer tree keypair j
    (Z.lxor (shrincs_fxmss_spec_ancestor i j) 1).

Definition shrincs_slh_spec_fors_auth sk pk layer tree keypair i :=
  [seq shrincs_slh_spec_fors_sibling sk pk layer tree keypair i j | j <- iota 0 13].

Definition shrincs_slh_spec_fors_append sk pk layer tree keypair i
    (signature : option (seq UInt8)) j :=
  if signature is Some sig then
    if fors_node sk (wrepr U32 (Z.lxor (shrincs_fxmss_spec_ancestor i j) 1))
      (uint U32 j) pk layer tree keypair is Some sibling then Some (sig ++ sibling)
    else None
  else None.

Lemma shrincs_slh_spec_fors_append_fold sk pk layer tree keypair i sig js :
  (0 <= i < 2^32)%Z -> all (fun j => j < 32) js ->
  foldl (shrincs_slh_spec_fors_append sk pk layer tree keypair i) (Some sig) js =
    Some (sig ++ flatten [seq tval (shrincs_slh_spec_fors_sibling sk pk layer tree keypair i j)
      | j <- js]).
Proof.
move=> hi.
elim: js sig => [|j js ih] sig; first by rewrite /= cats0.
move/andP=> [/ltP hj hjs].
have hc := shrincs_slh_spec_node_ancestor hi (Nat.lt_le_incl _ _ hj).
have hs := shrincs_slh_spec_node_sibling hc hj.
cbn [foldl map flatten].
rewrite /shrincs_slh_spec_fors_append
  (shrincs_slh_spec_fors_honest_node_eq sk pk layer tree keypair hs).
rewrite (ih _ hjs).
by rewrite catA.
Qed.

Definition shrincs_slh_spec_fors_component sk pk layer tree keypair i :=
  fors_sk_gen sk pk layer tree keypair (uint U32 i) ++
    flatten [seq tval n | n <- shrincs_slh_spec_fors_auth sk pk layer tree keypair (Z.of_nat i)].

Definition shrincs_slh_spec_fors_append_component message sk pk layer tree keypair
    (signature : option (seq UInt8)) i :=
  if signature is Some sig then
    let index := shrincs_slh_spec_fors_index message i in
    foldl (shrincs_slh_spec_fors_append sk pk layer tree keypair (Z.of_nat index))
      (Some (sig ++ fors_sk_gen sk pk layer tree keypair (uint U32 index))) (iota 0 13)
  else None.

Lemma shrincs_slh_spec_fors_components_fold message sk pk layer tree keypair sig js :
  all (fun i => i < 10) js ->
  foldl (shrincs_slh_spec_fors_append_component message sk pk layer tree keypair)
    (Some sig) js =
  Some (sig ++ flatten [seq shrincs_slh_spec_fors_component sk pk layer tree keypair
    (shrincs_slh_spec_fors_index message i) | i <- js]).
Proof.
elim: js sig => [|i js ih] sig; first by rewrite /= cats0.
move/andP=> [hi hjs].
have hib := shrincs_slh_spec_fors_index_range message hi.
have hall : all (fun j => j < 32) (iota 0 13).
{ apply/allP=> j; rewrite mem_iota add0n; move/andP=> [_ /ltP hj]; apply/ltP; lia. }
cbn [foldl map flatten].
rewrite /shrincs_slh_spec_fors_append_component
  (shrincs_slh_spec_fors_append_fold sk pk layer tree keypair _ hib hall).
rewrite (ih _ hjs) /shrincs_slh_spec_fors_component /shrincs_slh_spec_fors_auth -map_comp.
by rewrite !catA.
Qed.

Lemma shrincs_slh_spec_fors_sign_eq message sk pk layer tree keypair :
  fors_sign message sk pk layer tree keypair =
  Some (slice (flatten [seq shrincs_slh_spec_fors_component sk pk layer tree keypair
    (shrincs_slh_spec_fors_index message i) | i <- iota 0 10]) 0 FORS_SIGNATURE_SIZE).
Proof.
rewrite /fors_sign.
change ((if foldl (shrincs_slh_spec_fors_append_component message sk pk layer tree keypair)
  (Some [::]) (iota 0 10) is Some sig then Some (slice sig 0 FORS_SIGNATURE_SIZE) else None) =
  Some (slice (flatten [seq shrincs_slh_spec_fors_component sk pk layer tree keypair
    (shrincs_slh_spec_fors_index message i) | i <- iota 0 10]) 0 FORS_SIGNATURE_SIZE)).
have hall : all (fun i => i < 10) (iota 0 10).
{ apply/allP=> i; rewrite mem_iota add0n; by move/andP=> [_ hi]. }
by rewrite (shrincs_slh_spec_fors_components_fold message sk pk layer tree keypair [::] hall).
Qed.

Lemma shrincs_slh_spec_fors_total message sk pk layer tree keypair :
  exists signature, fors_sign message sk pk layer tree keypair = Some signature.
Proof.
rewrite shrincs_slh_spec_fors_sign_eq.
eexists; reflexivity.
Qed.
