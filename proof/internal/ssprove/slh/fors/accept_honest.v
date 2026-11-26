(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.accept_honest

    The acceptance of the FORS branch. A forgery that the filter of the FORS
    branch accepts has no inconsistent hypertree call, the honest list of
    FORS roots and no inner node with a collision, so each leaf of its FORS
    signature carries the image of the honest secret. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params instance model.address
  model.wots model.merkle model.xmss model.fors model.hypertree model.signature
  bridge.digest bridge.digits bridge.model bridge.table bridge.verify games
  wots.classes wots.universe fors.nodes fors.classes hypertree.layer
  hypertree.classify hypertree.forgery hypertree.merkle_extract fors.parse
  fors.roots fors.leaf_hop fors.universe fors.roots_hop fors.tree fors.tree_hop
  fors.tree_wit fors.tree_hop_ok.
From Shrincs.internal.ssprove.slh.sampling Require Import filter hop th_form tcr_service.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

#[local] Open Scope nat_scope.

(** A forgery with no inconsistent hypertree call recovers the honest FORS
    public key at the coordinates of its own digest. *)
Lemma slh_forgery_case_none keys pk cm signature :
  pk.2 = slh_model_root pk.1 keys ->
  slh_dsa_verify cm.2 signature cm.1 pk.1 pk.2 ->
  shrincs_slh_forgery_case keys pk cm signature = None ->
  exists a idx fs,
    slh_fors_parse pk cm signature = Some (a, idx, fs) /\
    shrincs_slh_fors_recover shrincs_slh_sha256 pk.1 a idx fs =
    shrincs_slh_fors_public shrincs_slh_table pk.1 keys a.
Proof.
move=> hroot hv hnone.
rewrite -slh_model_verify_literal in hv.
rewrite /slh_model_verify in hv.
rewrite /shrincs_slh_forgery_case in hnone.
case hs: (size cm.1 <= 255); last by rewrite hs in hv.
rewrite hs in hv; rewrite hs in hnone.
cbv zeta in hv; cbv zeta in hnone.
case hc0: ((size signature == SPHX_SIGNATURE_SIZE) &&
  Z.leb (Z.of_nat (size (int_to_bytes (ws:=U8) (uint U8 0) 1 ++
    int_to_bytes (ws:=U8) (uint U8 (size cm.1)) 1 ++ cm.1 ++ cm.2)))
    (Z.sub (Z.pow 2 61) 49));
  last by rewrite hc0 in hv.
rewrite hc0 in hv; rewrite hc0 in hnone.
case hd: (slh_dsa_digest_message (slice signature 0 16) pk.1 pk.2
  (int_to_bytes (ws:=U8) (uint U8 0) 1 ++
   int_to_bytes (ws:=U8) (uint U8 (size cm.1)) 1 ++ cm.1 ++ cm.2))
  => [[digest tree] leaf].
rewrite hd in hv; rewrite hd in hnone.
cbv iota in hv; cbv iota in hnone.
have [htr hlf] := shrincs_slh_digest_ranges hd.
have ht36 : Z.to_nat (wunsigned tree) < expn 2 36.
{ apply: shrincs_slh_Z_to_nat_lt.
  by change (Z.of_nat 36) with 36%Z. }
have hl9 : Z.to_nat (wunsigned leaf) < expn 2 9.
{ apply: shrincs_slh_Z_to_nat_lt.
  by change (Z.of_nat 9) with 9%Z. }
have hi := shrincs_slh_index_bound ht36 hl9.
move/eqP: hv => hrec.
set a0 := (0, Z.to_nat (wunsigned tree), Z.to_nat (wunsigned leaf)) in hrec hnone.
set idx := shrincs_slh_digest_index tree leaf in hi hrec hnone.
set node := shrincs_slh_fors_recover shrincs_slh_sha256 pk.1 a0
  (shrincs_slh_sha256_fors_indices digest)
  (shrincs_slh_decode_fors (slice signature 16 FORS_SIGNATURE_SIZE)) in hrec hnone.
set hts := shrincs_slh_decode_hypertree
  (slice signature (16 + FORS_SIGNATURE_SIZE) HYPERTREE_SIGNATURE_SIZE) in hrec hnone.
set M0 := shrincs_slh_fors_public shrincs_slh_table pk.1 keys a0 in hnone.
have hrec' : shrincs_slh_hypertree_recover shrincs_slh_table pk.1 idx node hts =
    shrincs_slh_xmss_node shrincs_slh_table pk.1 keys (4, 0, 0) slh_xmss_height 0
  := etrans (shrincs_slh_table_recover_eq pk.1 idx node hts) (etrans hrec hroot).
have hc := @shrincs_slh_hypertree_case_ok shrincs_slh_table pk.1 keys
  shrincs_slh_table_antichain M0 idx node hts hi hrec'.
move: hc; rewrite hnone => hnode.
exists a0, (shrincs_slh_sha256_fors_indices digest),
  (shrincs_slh_decode_fors (slice signature 16 FORS_SIGNATURE_SIZE)).
split; last exact: hnode.
rewrite /slh_fors_parse hs.
cbv zeta.
rewrite hc0 hd.
by cbv iota.
Qed.

(** The forged roots are the honest ones when the roots hop has no witness. *)
Lemma slh_roots_honest keys pk cm signature a idx fs :
  slh_fors_parse pk cm signature = Some (a, idx, fs) ->
  shrincs_slh_fors_recover shrincs_slh_sha256 pk.1 a idx fs =
  shrincs_slh_fors_public shrincs_slh_table pk.1 keys a ->
  slh_fors_roots_wit keys pk cm signature = None ->
  slh_fors_recovered_roots shrincs_slh_table pk.1 a idx fs =
  slh_fors_honest_roots shrincs_slh_table pk.1 keys a.
Proof.
move=> hp hrec hw.
have hh : shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_roots_address a)
    (slh_fors_recovered_roots shrincs_slh_table pk.1 a idx fs) =
  shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_roots_address a)
    (slh_fors_honest_roots shrincs_slh_table pk.1 keys a) := hrec.
move: hw; rewrite /slh_fors_roots_wit hp.
case hne: (slh_fors_recovered_roots shrincs_slh_table pk.1 a idx fs !=
  slh_fors_honest_roots shrincs_slh_table pk.1 keys a).
- by rewrite hh eqxx.
- by move/negbT: hne; rewrite negbK => /eqP.
Qed.

(** The honest inner call of a tree of an instance is a union tree target. *)
Lemma slh_fors_inner_in pp keys (a : shrincs_slh_coord) lvl p :
  a.1.1 = 0 -> a.1.2 < 2 ^ 36 -> a.2 < 2 ^ slh_xmss_height ->
  lvl < slh_fors_height ->
  p %/ 2 ^ (slh_fors_height - lvl.+1) < slh_fors_count ->
  hcall_trace (shrincs_slh_fors_address a lvl.+1 p)
    [:: slh_fors_node_val pp keys a lvl p.*2;
        slh_fors_node_val pp keys a lvl p.*2.+1] \in slh_tree_targets pp keys.
Proof.
move=> hl h36 hk hlvl hp.
rewrite slh_tree_targets_eq mem_cat; apply/orP; right.
rewrite /slh_fors_forest_targets.
apply/flatten_mapP.
exists (a.1.2 * 2 ^ slh_xmss_height + a.2).
- rewrite mem_iota add0n leq0n /=.
  rewrite slh_fors_instance_count_eq.
  exact: slh_idx_lt_gen h36 hk.
- rewrite (slh_fors_inst_flat a hl hk) /slh_fors_inst_inner.
  apply/flatten_mapP.
  exists (p %/ 2 ^ (slh_fors_height - lvl.+1)).
  + by rewrite mem_iota add0n leq0n hp.
  + apply/mapP; exists (lvl.+1, p) => //.
    rewrite slh_node_ids_mem.
    by rewrite hlvl eqxx.
Qed.

Local Opaque slh_tree_targets slh_fors_instance_count.

Lemma slh_fors_message_inj a h p (l r l' r' : bytes 16) :
  0 < h ->
  slh_th_message (shrincs_slh_fors_address a h p) [:: l; r] =
  slh_th_message (shrincs_slh_fors_address a h p) [:: l'; r'] ->
  l = l' /\ r = r'.
Proof.
move=> h0.
rewrite /slh_th_message /=.
have -> : (h == 0) = false by case: h h0.
move=> he.
have [e1 e2] := slh_cat_tval_inj _ _ _ _ he.
by rewrite e1 e2.
Qed.

(** A forged leaf image on a tree with the honest root: the first node on
    the path that is inconsistent is a witness of the union tree hop. *)
Lemma slh_tree_wit_fors keys pk cm signature a idx fs (jj : 'I_slh_fors_count) :
  slh_fors_parse pk cm signature = Some (a, idx, fs) ->
  shrincs_slh_forgery_case keys pk cm signature = None ->
  tnth (slh_fors_recovered_roots shrincs_slh_table pk.1 a idx fs) jj =
  tnth (slh_fors_honest_roots shrincs_slh_table pk.1 keys a) jj ->
  shrincs_slh_sha256_hash pk.1
    (shrincs_slh_fors_address a 0 (shrincs_slh_fors_index idx jj))
    [:: (tnth fs jj).1] !=
  shrincs_slh_fors_leaf shrincs_slh_table pk.1 keys a
    (shrincs_slh_fors_index idx jj) ->
  isSome (slh_tree_wit keys pk cm signature).
Proof.
move=> hp hcase hroot hne.
have [ha0 [ha1 ha2]] := slh_fors_parse_range _ _ _ _ _ _ hp.
have ha2' : a.2 < 2 ^ slh_xmss_height := ha2.
set index := shrincs_slh_fors_index idx jj in hroot hne.
set auth : seq (bytes 16) := (tnth fs jj).2.
set leaf' := shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_address a 0 index)
  [:: (tnth fs jj).1] in hne.
set lf := shrincs_slh_fors_leaf shrincs_slh_table pk.1 keys a.
set fh := shrincs_slh_fors_hash shrincs_slh_table pk.1 a.
have hrec : shrincs_slh_path_value fh index auth leaf' slh_fors_height =
    shrincs_slh_node lf fh slh_fors_height (index %/ 2 ^ slh_fors_height).
{ rewrite -shrincs_slh_path_value_recover.
  move: hroot; rewrite !tnth_mktuple => hroot.
  rewrite /index shrincs_slh_fors_index_root.
  exact: hroot. }
have [j hj [hnode hbad]] := shrincs_slh_path_first_bad hrec hne.
set p := index %/ 2 ^ j.+1.
set path := shrincs_slh_path_value fh index auth leaf'.
set mi := merkle_inputs index j (path j) (nth leaf' auth j).
have hS : path j.+1 = fh j.+1 p mi.1 mi.2.
{ by rewrite /path shrincs_slh_path_valueS /shrincs_slh_merkle_step
    /mi /merkle_inputs; case: (odd _). }
have hhon := merkle_inputs_node lf fh j index.
have hmi_ne : (mi.1, mi.2) != (shrincs_slh_node lf fh j p.*2,
    shrincs_slh_node lf fh j p.*2.+1).
{ rewrite -hhon.
  apply/negP => /eqP he.
  have hm : mi = merkle_inputs index j (shrincs_slh_node lf fh j (index %/ 2 ^ j))
      (shrincs_slh_node lf fh j (shrincs_slh_sibling (index %/ 2 ^ j))).
  { exact: etrans (surjective_pairing mi) he. }
  have := merkle_inputs_inj index j _ _ _ _ hm.
  case => e1 e2.
  case/orP: hbad => /negP h; apply: h; apply/eqP.
  - exact: e1.
  - exact: e2. }
rewrite /slh_tree_wit hcase hp.
set cands := slh_fors_cands pk.1 keys a idx fs.
have hc : slh_fors_cand pk.1 keys a idx fs jj j \in cands.
{ rewrite /cands /slh_fors_cands.
  apply/flatten_mapP; exists jj; first by rewrite mem_enum.
  apply/mapP; exists j => //.
  by rewrite mem_iota add0n leq0n hj. }
have hc12 : (slh_fors_cand pk.1 keys a idx fs jj j).1.2 = [:: mi.1; mi.2].
{ by rewrite /slh_fors_cand /mi /merkle_inputs; case: (odd _). }
have hp' : p %/ 2 ^ (slh_fors_height - j.+1) < slh_fors_count.
{ rewrite /p -divnMA -expnD subnKC // /index.
  by rewrite shrincs_slh_fors_index_root. }
have hchk : isSome (slh_tree_check pk
    (slh_fors_cand pk.1 keys a idx fs jj j).1.1
    (slh_fors_cand pk.1 keys a idx fs jj j).1.2
    (slh_fors_cand pk.1 keys a idx fs jj j).2 (slh_tree_targets pk.1 keys)).
{ have hc11 : (slh_fors_cand pk.1 keys a idx fs jj j).1.1 =
    shrincs_slh_fors_address a j.+1 p by [].
  have hc2 : (slh_fors_cand pk.1 keys a idx fs jj j).2 =
    [:: slh_fors_node_val pk.1 keys a j p.*2;
        slh_fors_node_val pk.1 keys a j p.*2.+1] by [].
  rewrite hc11 hc12 hc2.
  have hcond : [&& slh_hash_tag (shrincs_slh_fors_address a j.+1 p),
      slh_tree_class (slh_th_tweak (shrincs_slh_fors_address a j.+1 p)),
      hcall_trace (shrincs_slh_fors_address a j.+1 p)
        [:: slh_fors_node_val pk.1 keys a j p.*2;
            slh_fors_node_val pk.1 keys a j p.*2.+1] \in
        slh_tree_targets pk.1 keys,
      slh_th_message (shrincs_slh_fors_address a j.+1 p) [:: mi.1; mi.2] !=
      slh_th_message (shrincs_slh_fors_address a j.+1 p)
        [:: slh_fors_node_val pk.1 keys a j p.*2;
            slh_fors_node_val pk.1 keys a j p.*2.+1] &
      shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_address a j.+1 p)
        [:: mi.1; mi.2] ==
      shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_address a j.+1 p)
        [:: slh_fors_node_val pk.1 keys a j p.*2;
            slh_fors_node_val pk.1 keys a j p.*2.+1]].
  { apply/and5P; split.
    - exact: slh_fors_tag.
    - apply: slh_fors_inner_tree_class.
      exact: (slh_fors_inner_tweak_class a j.+1 p (ltn0Sn j)
        (Z.le_lt_trans _ _ _ (proj1 (Znat.Nat2Z.inj_le _ _) (leP hj))
          slh_fors_height_wb)).
    - exact: slh_fors_inner_in pk.1 keys a j p ha0 ha1 ha2' hj hp'.
    - apply/negP => /eqP he.
      have [e1 e2] := slh_fors_message_inj _ _ _ _ _ _ _ (ltn0Sn j) he.
      move/negP: hmi_ne; apply.
      by apply/eqP; rewrite e1 e2.
    - apply/eqP.
      exact: (etrans (esym hS) hnode). }
  rewrite /slh_tree_check; cbv zeta.
  by rewrite hcond. }
case hchk': (slh_tree_check pk
    (slh_fors_cand pk.1 keys a idx fs jj j).1.1
    (slh_fors_cand pk.1 keys a idx fs jj j).1.2
    (slh_fors_cand pk.1 keys a idx fs jj j).2 (slh_tree_targets pk.1 keys))
  => [w|]; last by rewrite hchk' in hchk.
have hw : w \in pmap (fun c => slh_tree_check pk c.1.1 c.1.2 c.2
    (slh_tree_targets pk.1 keys)) cands.
{ rewrite mem_pmap.
  apply/mapP; exists (slh_fors_cand pk.1 keys a idx fs jj j) => //. }
move: hw.
by case: (pmap _ cands) => [|x l].
Qed.
