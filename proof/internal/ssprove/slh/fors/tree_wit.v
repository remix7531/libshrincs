(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.tree_wit

    The witness of the union tree hop, computed from the forgery. The first
    inconsistent call of the hypertree classification, if it sits at a
    tree-class address, is checked against the committed targets; if the
    hypertree is consistent, the FORS signature of the forgery is searched
    for the first inconsistent inner node of a tree. A candidate becomes a
    witness only when its inputs differ from the honest ones and hash alike,
    so every witness is a collision at a committed target. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.fors model.merkle bridge.table games fors.classes wots.classes
  hypertree.layer hypertree.merkle_extract hypertree.forgery wots.universe
  fors.universe fors.leaf_hop fors.parse fors.tree_hop fors.tree_fresh fors.tree_case
  model.hypertree model.signature bridge.model.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service th_form kprog.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

#[local] Open Scope nat_scope.

(** A candidate collision at a tree-class address, checked against the
    committed targets. *)
Definition slh_tree_check (pk : slh_public_key) (ad : shrincs_slh_address)
    (x y : seq (bytes 16)) (targets : seq tcr_call) : option (nat * tcr_msg) :=
  let e := hcall_trace ad y in
  if [&& slh_hash_tag ad, slh_tree_class (slh_th_tweak ad), e \in targets,
         slh_th_message ad x != slh_th_message ad y &
         shrincs_slh_sha256_hash pk.1 ad x == shrincs_slh_sha256_hash pk.1 ad y]
  then Some (index e targets, slh_th_message ad x) else None.

Lemma slh_tree_check_sound pk ad x y targets j m :
  slh_tree_check pk ad x y targets = Some (j, m) ->
  exists t m0,
    [/\ qnth targets j = Some (t, m0), m != m0 &
        Th pk.1 t m = Th pk.1 t m0].
Proof.
rewrite /slh_tree_check.
case hc: [&& _, _, _, _ & _] => //.
case: (and5P hc) => htag _ hmem hne /eqP hh [<- <-].
have hix : index (hcall_trace ad y) targets < size targets by rewrite index_mem.
have [v hv] := qnth_some _ _ hix.
have hn := qnth_nth (hcall_trace ad y) _ _ v hv.
rewrite nth_index // in hn.
rewrite -hn in hv.
exists (slh_th_tweak ad), (slh_th_message ad y).
split => //.
- exact: etrans (esym (shrincs_slh_sha256_hash_Th pk.1 ad x htag))
    (etrans hh (shrincs_slh_sha256_hash_Th pk.1 ad y htag)).
Qed.

(* ------------------------------------------------------------------ *)
(** ** The FORS candidates *)

Definition slh_fors_cand pp keys (a : shrincs_slh_coord)
    (idx : shrincs_slh_fors_indices)
    (fs : shrincs_slh_byte_fors_signature) (jj : 'I_slh_fors_count)
    (lvl : nat) :
    shrincs_slh_address * seq (bytes 16) * seq (bytes 16) :=
  let index := shrincs_slh_fors_index idx jj in
  let auth : seq (bytes 16) := (tnth fs jj).2 in
  let leaf' := shrincs_slh_sha256_hash pp (shrincs_slh_fors_address a 0 index)
    [:: (tnth fs jj).1] in
  let path := shrincs_slh_path_value
    (shrincs_slh_fors_hash shrincs_slh_table pp a) index auth leaf' in
  let p := index %/ 2 ^ lvl.+1 in
  (shrincs_slh_fors_address a lvl.+1 p,
   (if odd (index %/ 2 ^ lvl) then [:: nth leaf' auth lvl; path lvl]
    else [:: path lvl; nth leaf' auth lvl]),
   [:: slh_fors_node_val pp keys a lvl p.*2;
       slh_fors_node_val pp keys a lvl p.*2.+1]).

Definition slh_fors_cands pp keys a idx fs :
    seq (shrincs_slh_address * seq (bytes 16) * seq (bytes 16)) :=
  flatten [seq [seq slh_fors_cand pp keys a idx fs jj lvl
                  | lvl <- iota 0 slh_fors_height]
    | jj <- enum 'I_slh_fors_count].

(* ------------------------------------------------------------------ *)
(** ** The witness *)

Definition slh_tree_wit (keys : shrincs_slh_secret_table) (pk : slh_public_key)
    (cm : slh_message) (sg : slh_signature) : option (nat * tcr_msg) :=
  match shrincs_slh_forgery_case keys pk cm sg with
  | Some (CaseColl ad x y) =>
      slh_tree_check pk ad x y (slh_tree_targets pk.1 keys)
  | Some (CasePre _ _ _) => None
  | None =>
      match slh_fors_parse pk cm sg with
      | None => None
      | Some (a, idx, fs) =>
          ohead (pmap (fun c => slh_tree_check pk c.1.1 c.1.2 c.2
            (slh_tree_targets pk.1 keys)) (slh_fors_cands pk.1 keys a idx fs))
      end
  end.

Lemma slh_tree_wit_sound keys pk cm sg j m :
  slh_tree_wit keys pk cm sg = Some (j, m) ->
  exists t m0,
    [/\ qnth (slh_tree_targets pk.1 keys) j = Some (t, m0), m != m0 &
        Th pk.1 t m = Th pk.1 t m0].
Proof.
rewrite /slh_tree_wit.
case: (shrincs_slh_forgery_case keys pk cm sg) => [[ad x y|ad x y]|].
- exact: slh_tree_check_sound.
- by [].
- case: (slh_fors_parse pk cm sg) => [[[a idx] fs]|] //.
  move=> h.
  have hm := ohead_mem _ _ _ h.
  move: hm; rewrite mem_pmap => /mapP [c _ hc].
  exact: (slh_tree_check_sound pk c.1.1 c.1.2 c.2 _ j m (esym hc)).
Qed.
