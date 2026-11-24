(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.substitution

    Shared PRF outputs are reindexed at the natural addresses used by the
    stateless table model. Scheduled lookups preserve the keyed secrets. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params shape games scheme instance prf.inputs prf.schedule.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  model.merkle model.xmss model.fors model.hypertree instance bridge.table.
From Shrincs.internal.ssprove.shrincs Require Import prf.inputs prf.schedule prf.sampling.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

#[local] Open Scope nat_scope.

Definition shrincs_slh_prf_address_input (pp : bytes 16)
    (a : shrincs_slh_secret_address) : kh_M shrincs_khf_prf :=
  let: (layer, tree, tag, keypair, x, y) := a in
  if tag == 5 then
    shrincs_slh_wots_prf_input pp (uint U8 layer) (uint U64 tree)
      (uint U32 keypair) (uint U32 x)
  else
    shrincs_slh_fors_prf_input pp (uint U8 layer) (uint U64 tree)
      (uint U32 keypair) (uint U32 y).

Fixpoint shrincs_slh_reindex_table (pp : bytes 16)
    (tab : chMap (kh_M shrincs_khf_prf) (bytes 16))
    (addresses : seq shrincs_slh_secret_address) : shrincs_slh_secret_table :=
  if addresses is a :: rest then
    setm (shrincs_slh_reindex_table pp tab rest) a
      (odflt (zeros 16) (getm tab (shrincs_slh_prf_address_input pp a)))
  else emptym.

Lemma shrincs_slh_reindex_table_lookup pp tab addresses a :
  a \in addresses ->
  getm (shrincs_slh_reindex_table pp tab addresses) a =
    Some (odflt (zeros 16) (getm tab (shrincs_slh_prf_address_input pp a))).
Proof.
elim: addresses => [|x xs ih]; first by rewrite in_nil.
rewrite in_cons /shrincs_slh_reindex_table -/shrincs_slh_reindex_table setmE.
case: eqP => [->|hne]; first reflexivity.
exact: ih.
Qed.

Lemma shrincs_slh_reindex_real_lookup pp sk ms addresses a :
  a \in addresses -> shrincs_slh_prf_address_input pp a \in ms ->
  getm (shrincs_slh_reindex_table pp
    (shrincs_prf_table ms [seq kh_eval shrincs_khf_prf sk m | m <- ms]) addresses) a =
  Some (kh_eval shrincs_khf_prf sk (shrincs_slh_prf_address_input pp a)).
Proof.
move=> ha hm.
by rewrite shrincs_slh_reindex_table_lookup // shrincs_prf_table_real_lookup.
Qed.

Lemma shrincs_slh_table_wots_secrets_eq pp sk keys a :
  (forall i : 'I_slh_chain_count,
    getm keys (shrincs_slh_wots_prf_address a i) =
      Some (slh_prf instance.shrincs_slh_sha256 pp sk
        (shrincs_slh_wots_prf_address a i))) ->
  shrincs_slh_wots_secrets shrincs_slh_table pp keys a =
    shrincs_slh_wots_secrets instance.shrincs_slh_sha256 pp sk a.
Proof.
move=> hk.
apply: eq_from_tnth => i.
rewrite /shrincs_slh_wots_secrets !tnth_mktuple.
change (odflt (zeros 16) (getm keys (shrincs_slh_wots_prf_address a i)) =
  slh_prf instance.shrincs_slh_sha256 pp sk (shrincs_slh_wots_prf_address a i)).
by rewrite hk.
Qed.

Definition shrincs_slh_prf_addresses (fors : bool) layer trees leaves n :
    seq shrincs_slh_secret_address :=
  [seq (if fors then shrincs_slh_fors_prf_address else shrincs_slh_wots_prf_address)
    (layer, x.1, x.2.1) x.2.2 | x <- shrincs_slh_prf_slots trees leaves n].

Lemma shrincs_slh_prf_addresses_inputs pp fors layer trees leaves n :
  [seq shrincs_slh_prf_address_input pp a |
    a <- shrincs_slh_prf_addresses fors layer trees leaves n] =
  shrincs_slh_prf_queries pp fors (uint U8 layer) trees leaves n.
Proof.
rewrite /shrincs_slh_prf_addresses /shrincs_slh_prf_queries -map_comp.
apply: eq_map => [[t [k j]]].
by case: fors.
Qed.

Lemma shrincs_slh_prf_addresses_mem fors layer trees leaves n t k j :
  t < trees -> k < leaves -> j < n ->
  (if fors then shrincs_slh_fors_prf_address else shrincs_slh_wots_prf_address)
    (layer, t, k) j \in shrincs_slh_prf_addresses fors layer trees leaves n.
Proof.
move=> ht hk hj.
apply/mapP.
exists (t, (k, j)); last reflexivity.
by rewrite shrincs_slh_prf_slots_mem ht hk hj.
Qed.

Definition shrincs_prf_lookup (tab : chMap (kh_M shrincs_khf_prf) (bytes 16))
    (m : kh_M shrincs_khf_prf) := odflt (zeros 16) (getm tab m).

Definition shrincs_prf_stateful_keys pp b d tab (a : shrincs_fxmss_coord) :=
  [seq shrincs_prf_lookup tab (shrincs_fxmss_prf_input pp a b d j)
    | j <- iota 0 wots_c_chain_count].

Lemma shrincs_prf_stateful_keys_real pp b d as_ ms sk a :
  a \in as_ ->
  (forall m, m \in shrincs_fxmss_prf_queries pp b d as_ -> m \in ms) ->
  shrincs_prf_stateful_keys pp b d
    (shrincs_prf_table ms [seq kh_eval shrincs_khf_prf sk m | m <- ms]) a =
  [seq kh_eval shrincs_khf_prf sk (shrincs_fxmss_prf_input pp a b d j)
    | j <- iota 0 wots_c_chain_count].
Proof.
move=> ha hm.
rewrite /shrincs_prf_stateful_keys.
apply/eq_in_map => j hj.
rewrite /shrincs_prf_lookup shrincs_prf_table_real_lookup //.
apply: hm.
apply/allpairsP.
by exists (a, j).
Qed.

Lemma shrincs_prf_schedule_stateful_mem pp b d m :
  m \in shrincs_fxmss_prf_queries pp b (uint U8 d) (shrincs_fxmss_schedule (b, d)) ->
  m \in shrincs_prf_schedule pp b d.
Proof.
move=> hm.
by rewrite /shrincs_prf_schedule shrincs_prf_queries_mem hm.
Qed.

Definition shrincs_prf_real_table pp b d sk :=
  shrincs_prf_table (shrincs_prf_schedule pp b d)
    [seq kh_eval shrincs_khf_prf sk m | m <- shrincs_prf_schedule pp b d].

Lemma shrincs_prf_stateful_schedule_keys pp b d sk a :
  a \in shrincs_fxmss_schedule (b, d) ->
  shrincs_prf_stateful_keys pp b (uint U8 d) (shrincs_prf_real_table pp b d sk) a =
    shrincs_fxmss_leaf_keys shrincs_fxmss_sha256 a b (uint U8 d) pp sk.
Proof.
move=> ha.
rewrite shrincs_fxmss_prf_leaf_keys_eq.
exact: shrincs_prf_stateful_keys_real ha (shrincs_prf_schedule_stateful_mem pp b d).
Qed.

Lemma shrincs_prf_stateful_root pp b d sk :
  shrincs_fxmss_structure_legal b d ->
  shrincs_fxmss_node shrincs_fxmss_sha256
    (shrincs_prf_stateful_keys pp b (uint U8 d) (shrincs_prf_real_table pp b d sk))
    (uint U64 0) (uint U8 255) pp b (uint U8 d) =
  shrincs_fxmss_node shrincs_fxmss_sha256
    (shrincs_fxmss_derived_keys shrincs_fxmss_sha256 pp sk b (uint U8 d))
    (uint U64 0) (uint U8 255) pp b (uint U8 d).
Proof.
move=> hl.
apply: shrincs_fxmss_prf_root_congr hl _.
exact: shrincs_prf_stateful_schedule_keys.
Qed.

Lemma shrincs_prf_stateful_sign pp b d sk q a md :
  shrincs_fxmss_select_leaf b d q = Some a ->
  shrincs_fxmss_sign shrincs_fxmss_sha256 md
    (shrincs_prf_stateful_keys pp b (uint U8 d) (shrincs_prf_real_table pp b d sk))
    a.2 a.1 pp b (uint U8 d) =
  shrincs_fxmss_sign shrincs_fxmss_sha256 md
    (shrincs_fxmss_derived_keys shrincs_fxmss_sha256 pp sk b (uint U8 d))
    a.2 a.1 pp b (uint U8 d).
Proof.
move=> ha.
apply: shrincs_fxmss_prf_sign_selected_congr ha _.
exact: shrincs_prf_stateful_schedule_keys.
Qed.

Lemma shrincs_slh_reindex_wots_secrets pp sk ms addresses a :
  (forall i : 'I_slh_chain_count,
    shrincs_slh_wots_prf_address a i \in addresses) ->
  (forall addr, addr \in addresses -> shrincs_slh_prf_address_input pp addr \in ms) ->
  shrincs_slh_wots_secrets shrincs_slh_table pp
    (shrincs_slh_reindex_table pp
      (shrincs_prf_table ms [seq kh_eval shrincs_khf_prf sk m | m <- ms]) addresses) a =
  shrincs_slh_wots_secrets instance.shrincs_slh_sha256 pp sk a.
Proof.
move=> ha hm.
apply: shrincs_slh_table_wots_secrets_eq => i.
by rewrite shrincs_slh_reindex_real_lookup ?ha ?hm ?ha.
Qed.

Lemma shrincs_slh_reindex_fors_secret pp sk ms addresses a i :
  shrincs_slh_fors_prf_address a i \in addresses ->
  shrincs_slh_prf_address_input pp (shrincs_slh_fors_prf_address a i) \in ms ->
  shrincs_slh_fors_secret shrincs_slh_table pp
    (shrincs_slh_reindex_table pp
      (shrincs_prf_table ms [seq kh_eval shrincs_khf_prf sk m | m <- ms]) addresses) a i =
  shrincs_slh_fors_secret instance.shrincs_slh_sha256 pp sk a i.
Proof.
move=> ha hm.
change (odflt (zeros 16) (getm (shrincs_slh_reindex_table pp
  (shrincs_prf_table ms [seq kh_eval shrincs_khf_prf sk m | m <- ms]) addresses)
  (shrincs_slh_fors_prf_address a i)) =
  shrincs_slh_fors_secret instance.shrincs_slh_sha256 pp sk a i).
by rewrite shrincs_slh_reindex_real_lookup.
Qed.

Local Lemma shrincs_prf_node_congr (N : eqType) (f g : nat -> N)
    (hash : nat -> nat -> N -> N -> N) cap height index :
  (forall j, j < cap -> f j = g j) ->
  index.+1 * 2 ^ height <= cap ->
  shrincs_slh_node f hash height index = shrincs_slh_node g hash height index.
Proof.
move=> he.
elim: height index => [|height ih] index hb.
- apply: he.
  by move: hb; rewrite expn0 muln1.
- have hr : index.*2.+2 * 2 ^ height <= cap.
  { by rewrite -doubleS -muln2 -mulnA -expnS. }
  have hl : index.*2.+1 * 2 ^ height <= cap.
  { exact: leq_trans (leq_mul (leqnSn _) (leqnn _)) hr. }
  cbn [shrincs_slh_node].
  by rewrite (ih _ hl) (ih _ hr).
Qed.

Local Lemma shrincs_prf_sibling_bound n cap :
  n < cap.*2 -> shrincs_slh_sibling n < cap.*2.
Proof.
move=> hn.
have hh : n./2 < cap by rewrite -divn2 ltn_divLR // muln2.
have he := odd_double_half n.
rewrite /shrincs_slh_sibling.
case ho: (odd n) in he *.
- rewrite -{1}he add1n.
  by rewrite /= ltn_double.
- rewrite -{1}he add0n.
  by rewrite -doubleS leq_double.
Qed.

Local Lemma shrincs_prf_auth_node_bound cap height index j :
  j < height -> index < cap * 2 ^ height ->
  (shrincs_slh_sibling (index %/ 2 ^ j)).+1 * 2 ^ j <= cap * 2 ^ height.
Proof.
move=> hj hi.
have he : (cap * 2 ^ (height - j.+1)).*2 * 2 ^ j = cap * 2 ^ height.
{ by rewrite -muln2 -!mulnA -expnS -expnD subnK. }
have hn : index %/ 2 ^ j < (cap * 2 ^ (height - j.+1)).*2.
{ by rewrite ltn_divLR ?expn_gt0 // he. }
have hs := shrincs_prf_sibling_bound _ _ hn.
rewrite -he.
exact: leq_mul hs (leqnn _).
Qed.

Local Lemma shrincs_prf_auth_congr (N : eqType) (f g : nat -> N)
    (hash : nat -> nat -> N -> N -> N) cap height index :
  (forall j, j < cap * 2 ^ height -> f j = g j) ->
  index < cap * 2 ^ height ->
  shrincs_slh_auth f hash height index = shrincs_slh_auth g hash height index.
Proof.
move=> he hi.
rewrite /shrincs_slh_auth.
apply/eq_in_map => j.
rewrite mem_iota add0n => /andP [_ hj].
apply: shrincs_prf_node_congr he _.
exact: shrincs_prf_auth_node_bound hj hi.
Qed.

Lemma shrincs_slh_table_xmss_leaf_eq pp sk keys a i :
  (forall c : 'I_slh_chain_count,
    getm keys (shrincs_slh_wots_prf_address (a.1.1, a.1.2, i) c) =
      Some (slh_prf instance.shrincs_slh_sha256 pp sk
        (shrincs_slh_wots_prf_address (a.1.1, a.1.2, i) c))) ->
  shrincs_slh_xmss_leaf shrincs_slh_table pp keys a i =
    shrincs_slh_xmss_leaf instance.shrincs_slh_sha256 pp sk a i.
Proof.
move=> hk.
rewrite /shrincs_slh_xmss_leaf (shrincs_slh_table_wots_secrets_eq _ _ _ _ hk).
reflexivity.
Qed.

Lemma shrincs_slh_table_xmss_node_eq pp sk keys a cap h i :
  (forall j, j < cap -> forall c : 'I_slh_chain_count,
    getm keys (shrincs_slh_wots_prf_address (a.1.1, a.1.2, j) c) =
      Some (slh_prf instance.shrincs_slh_sha256 pp sk
        (shrincs_slh_wots_prf_address (a.1.1, a.1.2, j) c))) ->
  i.+1 * 2 ^ h <= cap ->
  shrincs_slh_xmss_node shrincs_slh_table pp keys a h i =
    shrincs_slh_xmss_node instance.shrincs_slh_sha256 pp sk a h i.
Proof.
move=> hk hb.
apply: shrincs_prf_node_congr hb.
move=> j hj.
exact: shrincs_slh_table_xmss_leaf_eq (hk j hj).
Qed.

Lemma shrincs_slh_table_xmss_sign_eq pp sk keys a message :
  (forall j, j < 2 ^ slh_xmss_height -> forall c : 'I_slh_chain_count,
    getm keys (shrincs_slh_wots_prf_address (a.1.1, a.1.2, j) c) =
      Some (slh_prf instance.shrincs_slh_sha256 pp sk
        (shrincs_slh_wots_prf_address (a.1.1, a.1.2, j) c))) ->
  a.2 < 2 ^ slh_xmss_height ->
  shrincs_slh_xmss_sign shrincs_slh_table pp keys a message =
    shrincs_slh_xmss_sign instance.shrincs_slh_sha256 pp sk a message.
Proof.
move=> hk ha.
have hw : shrincs_slh_wots_secrets shrincs_slh_table pp keys a =
  shrincs_slh_wots_secrets instance.shrincs_slh_sha256 pp sk a.
{ apply: shrincs_slh_table_wots_secrets_eq.
  case: a hk ha => [[l t] k] hk ha.
  exact: hk ha. }
rewrite /shrincs_slh_xmss_sign hw.
congr (_, _).
apply: val_inj.
change (shrincs_slh_auth (shrincs_slh_xmss_leaf shrincs_slh_table pp keys a)
  (shrincs_slh_xmss_hash shrincs_slh_table pp a) slh_xmss_height a.2 =
  shrincs_slh_auth (shrincs_slh_xmss_leaf instance.shrincs_slh_sha256 pp sk a)
  (shrincs_slh_xmss_hash shrincs_slh_table pp a) slh_xmss_height a.2).
apply: (@shrincs_prf_auth_congr _ _ _ _ 1).
- rewrite mul1n => j hj.
  exact: shrincs_slh_table_xmss_leaf_eq (hk j hj).
- by rewrite mul1n.
Qed.

Lemma shrincs_slh_table_fors_secret_eq pp sk keys a i :
  getm keys (shrincs_slh_fors_prf_address a i) =
    Some (slh_prf instance.shrincs_slh_sha256 pp sk (shrincs_slh_fors_prf_address a i)) ->
  shrincs_slh_fors_secret shrincs_slh_table pp keys a i =
    shrincs_slh_fors_secret instance.shrincs_slh_sha256 pp sk a i.
Proof.
move=> hk.
change (odflt (zeros 16) (getm keys (shrincs_slh_fors_prf_address a i)) =
  slh_prf instance.shrincs_slh_sha256 pp sk (shrincs_slh_fors_prf_address a i)).
by rewrite hk.
Qed.

Lemma shrincs_slh_table_fors_node_eq pp sk keys a cap h i :
  (forall j, j < cap -> getm keys (shrincs_slh_fors_prf_address a j) =
    Some (slh_prf instance.shrincs_slh_sha256 pp sk (shrincs_slh_fors_prf_address a j))) ->
  i.+1 * 2 ^ h <= cap ->
  shrincs_slh_fors_node shrincs_slh_table pp keys a h i =
    shrincs_slh_fors_node instance.shrincs_slh_sha256 pp sk a h i.
Proof.
move=> hk hb.
apply: shrincs_prf_node_congr hb => j hj.
rewrite /shrincs_slh_fors_leaf (shrincs_slh_table_fors_secret_eq _ _ _ _ _ (hk j hj)).
reflexivity.
Qed.

Lemma shrincs_prf_fors_index_bound indices j :
  shrincs_slh_fors_index indices j < slh_fors_count * 2 ^ slh_fors_height.
Proof.
rewrite /shrincs_slh_fors_index.
apply: leq_trans (_ : j * 2 ^ slh_fors_height + 2 ^ slh_fors_height <= _).
- by rewrite -addnS leq_add2l; exact: ltn_ord.
- rewrite addnC -mulSn.
  exact: leq_mul (ltn_ord j) (leqnn _).
Qed.

Lemma shrincs_slh_table_fors_sign_eq pp sk keys a indices :
  (forall j, j < slh_fors_count * 2 ^ slh_fors_height ->
    getm keys (shrincs_slh_fors_prf_address a j) =
      Some (slh_prf instance.shrincs_slh_sha256 pp sk (shrincs_slh_fors_prf_address a j))) ->
  shrincs_slh_fors_sign shrincs_slh_table pp keys a indices =
    shrincs_slh_fors_sign instance.shrincs_slh_sha256 pp sk a indices.
Proof.
move=> hk.
apply: eq_from_tnth => j.
rewrite /shrincs_slh_fors_sign !tnth_mktuple.
have hb := shrincs_prf_fors_index_bound indices j.
rewrite (shrincs_slh_table_fors_secret_eq _ _ _ _ _ (hk _ hb)).
congr (_, _).
apply: val_inj.
apply: (@shrincs_prf_auth_congr _ _ _ _ slh_fors_count) hb.
move=> i hi.
rewrite /shrincs_slh_fors_leaf (shrincs_slh_table_fors_secret_eq _ _ _ _ _ (hk i hi)).
reflexivity.
Qed.
