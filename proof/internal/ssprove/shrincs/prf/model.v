(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.model

    The full signing model shares one table across stateful and stateless
    secret derivations. Message randomizers are explicit inputs to signing. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params shape scheme instance
  model.wire bridge.model.
From Shrincs.internal.ssprove.slh Require Import params instance model.address
  model.wots model.xmss model.fors model.hypertree model.signature bridge.table
  bridge.model.
From Shrincs.internal.ssprove.shrincs Require Import prf.inputs prf.schedule
  prf.sampling prf.substitution.
From mathcomp Require Import word_ssrZ word.
From Stdlib Require Import BinInt.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

#[local] Open Scope nat_scope.

Definition shrincs_slh_table_addresses (layers : seq (nat * nat)) leaves chains
    fors_layer fors_trees fors_leaves fors_secrets :=
  flatten [seq shrincs_slh_prf_addresses false l.1 l.2 leaves chains | l <- layers] ++
  shrincs_slh_prf_addresses true fors_layer fors_trees fors_leaves fors_secrets.

Lemma shrincs_slh_table_addresses_inputs pp layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets :
  [seq shrincs_slh_prf_address_input pp a |
    a <- shrincs_slh_table_addresses layers leaves chains
      fors_layer fors_trees fors_leaves fors_secrets] =
  shrincs_slh_wots_prf_queries pp [seq (uint U8 l.1, l.2) | l <- layers] leaves chains ++
  shrincs_slh_prf_queries pp true (uint U8 fors_layer) fors_trees fors_leaves fors_secrets.
Proof.
rewrite /shrincs_slh_table_addresses map_cat shrincs_slh_prf_addresses_inputs.
congr (_ ++ _).
elim: layers => [|[l trees] layers ih]; first reflexivity.
rewrite /= map_cat shrincs_slh_prf_addresses_inputs.
by rewrite /shrincs_slh_wots_prf_queries /= in ih *; rewrite ih.
Qed.

Lemma shrincs_prf_queries_stateless_mem pp b d as_ layers encoded_layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets a :
  [seq (uint U8 l.1, l.2) | l <- layers] = encoded_layers ->
  a \in shrincs_slh_table_addresses layers leaves chains
    fors_layer fors_trees fors_leaves fors_secrets ->
  shrincs_slh_prf_address_input pp a \in
    shrincs_prf_queries pp b d as_ encoded_layers
      leaves chains (uint U8 fors_layer) fors_trees fors_leaves fors_secrets.
Proof.
move=> he ha.
have hm : shrincs_slh_prf_address_input pp a \in
  [seq shrincs_slh_prf_address_input pp x | x <-
    shrincs_slh_table_addresses layers leaves chains
      fors_layer fors_trees fors_leaves fors_secrets].
{ apply/mapP; by exists a. }
rewrite shrincs_slh_table_addresses_inputs he in hm.
rewrite /shrincs_prf_queries mem_cat.
apply/orP; right.
exact: hm.
Qed.

Lemma shrincs_prf_queries_five_stateless_mem pp b d as_
    l0 l1 l2 l3 l4 t0 t1 t2 t3 t4 leaves chains
    fors_layer fors_trees fors_leaves fors_secrets a :
  a \in shrincs_slh_table_addresses
    [:: (l0,t0); (l1,t1); (l2,t2); (l3,t3); (l4,t4)]
    leaves chains fors_layer fors_trees fors_leaves fors_secrets ->
  shrincs_slh_prf_address_input pp a \in
    shrincs_prf_queries pp b d as_
      [:: (uint U8 l0,t0); (uint U8 l1,t1); (uint U8 l2,t2);
          (uint U8 l3,t3); (uint U8 l4,t4)]
      leaves chains (uint U8 fors_layer) fors_trees fors_leaves fors_secrets.
Proof.
exact (@shrincs_prf_queries_stateless_mem pp b d as_
  [:: (l0,t0); (l1,t1); (l2,t2); (l3,t3); (l4,t4)]
  [:: (uint U8 l0,t0); (uint U8 l1,t1); (uint U8 l2,t2);
      (uint U8 l3,t3); (uint U8 l4,t4)]
  leaves chains fors_layer fors_trees fors_leaves fors_secrets a erefl).
Qed.

Definition shrincs_slh_secret_schedule :=
  shrincs_slh_table_addresses
    [:: (0, 2 ^ 36); (1, 2 ^ 27); (2, 2 ^ 18); (3, 2 ^ 9); (4, 2 ^ 0)]
    (2 ^ 9) 35 0 (2 ^ 36) (2 ^ 9) (10 * 2 ^ 13).

Definition shrincs_prf_stateless_keys pp tab :=
  shrincs_slh_reindex_table pp tab shrincs_slh_secret_schedule.

Lemma shrincs_prf_schedule_stateless_mem pp b d a :
  a \in shrincs_slh_secret_schedule ->
  shrincs_slh_prf_address_input pp a \in shrincs_prf_schedule pp b d.
Proof.
exact (@shrincs_prf_queries_five_stateless_mem pp b (uint U8 d)
  (fxmss.games.shrincs_fxmss_schedule (b,d))
  0 1 2 3 4 (2 ^ 36) (2 ^ 27) (2 ^ 18) (2 ^ 9) (2 ^ 0)
  (2 ^ 9) 35 0 (2 ^ 36) (2 ^ 9) (10 * 2 ^ 13) a).
Qed.

Definition shrincs_prf_public_key pp b d tab : option (bytes 48) :=
  let keys := shrincs_prf_stateless_keys pp tab in
  let sl_root := shrincs_slh_xmss_node shrincs_slh_table pp keys
    (4, 0, 0) slh_xmss_height 0 in
  let sf_keys := shrincs_prf_stateful_keys pp b (uint U8 d) tab in
  match shrincs_fxmss_node shrincs_fxmss_sha256 sf_keys
    (uint U64 0) (uint U8 255) pp b (uint U8 d) with
  | Some sf_root => Some [tuple of pp ++ sl_root ++ sf_root]
  | None => None
  end.

Definition shrincs_prf_stateful_signature pp b d tab a random digest :=
  match shrincs_fxmss_sign shrincs_fxmss_sha256 digest
    (shrincs_prf_stateful_keys pp b (uint U8 d) tab) a.2 a.1 pp b (uint U8 d) with
  | Some signature => shrincs_sf_encode a.1 random a.2 signature
  | None => None
  end.

Definition shrincs_prf_stateless_signature (pp sl_root sf_root : bytes 16) tab
    (random : bytes 16) (cm : shrincs_message) : shrincs_signature :=
  let message := shrincs_sf_bound_message cm.2 cm.1 sf_root in
  let: (digest, tree, leaf) := slh_dsa_digest_message random pp sl_root message in
  let tree_index := Z.to_nat (wunsigned tree) in
  let leaf_index := Z.to_nat (wunsigned leaf) in
  let a := (0, tree_index, leaf_index) in
  let keys := shrincs_prf_stateless_keys pp tab in
  let indices := shrincs_slh_sha256_fors_indices digest in
  let fors_signature := shrincs_slh_fors_sign shrincs_slh_table pp keys a indices in
  let fors_root := shrincs_slh_fors_recover shrincs_slh_table pp a indices fors_signature in
  let hypertree_signature := shrincs_slh_hypertree_sign shrincs_slh_table pp keys
    (tree_index * 2 ^ slh_xmss_height + leaf_index) fors_root in
  int_to_bytes (uint U8 FXMSS_HEIGHT) 1 ++ random ++
    shrincs_slh_encode_fors fors_signature ++ shrincs_slh_encode_hypertree hypertree_signature.

Lemma shrincs_prf_stateful_signature_real pp b d sk q a random digest :
  shrincs_fxmss_select_leaf b d q = Some a ->
  shrincs_prf_stateful_signature pp b d (shrincs_prf_real_table pp b d sk)
    a random digest =
  match fxmss_sign digest sk a.2 a.1 pp b (uint U8 d) with
  | Some signature => shrincs_sf_encode a.1 random a.2 signature
  | None => None
  end.
Proof.
move=> ha.
rewrite /shrincs_prf_stateful_signature (shrincs_prf_stateful_sign _ _ _ _ _ _ _ ha).
by rewrite shrincs_fxmss_sign_adapter.
Qed.
