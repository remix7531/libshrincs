(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.router.stateful

    Route the stateful forgery to the internal FXMSS experiment. Its public
    seed also seeds the locally simulated stateless signer. The router logs
    every signing attempt on either path and forwards one terminal forgery;
    a rejected candidate is replaced by an empty, unparsable signature. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  toolkit.sample_seq toolkit.relational_rules chain.ud.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.fxmss Require Import params games instance
  bridge.model bridge.adapter bound.canonical bound.post_prf prf.inputs prf.schedule prf.sampling
  shape scheme leaf.known_message.
From Shrincs.internal.ssprove.slh Require Import params model.xmss bridge.table.
From Shrincs.internal.ssprove.shrincs Require Import prf.inputs prf.schedule
  prf.sampling prf.substitution prf.model prf.message prf.experiment router.split.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_stateful_st_loc := mkloc 3475
  (None : option (shrincs_prf_key_table × bytes 48)).
Definition shrincs_stateful_randomizers_loc := mkloc 3476
  (emptym : chMap (kh_M shrincs_khf_prf_msg) (bytes 16)).
Definition shrincs_stateful_log_loc := mkloc 3477
  ([::] : seq shrincs_message).
Definition shrincs_stateful_scnt_loc := mkloc 3478 (0 : nat).
Definition shrincs_stateful_hcnt_loc := mkloc 3479 (0 : nat).
Definition shrincs_stateful_done_loc := mkloc 3480 false.
Definition shrincs_stateful_locations : Locations := [fmap
  shrincs_stateful_st_loc; shrincs_stateful_randomizers_loc;
  shrincs_stateful_log_loc; shrincs_stateful_scnt_loc;
  shrincs_stateful_hcnt_loc; shrincs_stateful_done_loc].

Definition shrincs_stateful_stateless_schedule pp :=
  shrincs_slh_wots_prf_queries pp
    [:: (uint U8 0, 2 ^ 36); (uint U8 1, 2 ^ 27); (uint U8 2, 2 ^ 18);
      (uint U8 3, 2 ^ 9); (uint U8 4, 2 ^ 0)] (2 ^ 9) 35 ++
  shrincs_slh_prf_queries pp true (uint U8 0) (2 ^ 36) (2 ^ 9) (10 * 2 ^ 13).

Lemma shrincs_stateful_queries_split pp b d as_ layers encoded_layers
    leaves chains fors_layer fors_trees fors_leaves fors_secrets :
  [seq (uint U8 l.1, l.2) | l <- layers] = encoded_layers ->
  shrincs_prf_queries pp b d as_ encoded_layers leaves chains
    (uint U8 fors_layer) fors_trees fors_leaves fors_secrets =
  shrincs_fxmss_prf_queries pp b d as_ ++
    [seq shrincs_slh_prf_address_input pp a |
      a <- shrincs_slh_table_addresses layers leaves chains
        fors_layer fors_trees fors_leaves fors_secrets].
Proof.
move=> <-.
by rewrite /shrincs_prf_queries shrincs_slh_table_addresses_inputs.
Qed.

Lemma shrincs_stateful_schedule_split pp b d :
  shrincs_prf_schedule pp b d =
    shrincs_fxmss_prf_queries pp b (uint U8 d) (shrincs_fxmss_schedule (b, d)) ++
    shrincs_stateful_stateless_schedule pp.
Proof.
unfold shrincs_prf_schedule, shrincs_prf_queries,
  shrincs_stateful_stateless_schedule.
reflexivity.
Qed.

Lemma shrincs_stateful_uniform_keys_split pp sp :
  shrincs_prf_uniform_keys pp sp =
    (sf ← shrincs_prf_sample_table
      (shrincs_fxmss_prf_queries pp sp.1 (uint U8 sp.2)
        (shrincs_fxmss_schedule sp)) ;;
     sl ← shrincs_prf_sample_table (shrincs_stateful_stateless_schedule pp) ;;
     ret (unionm sf sl)).
Proof.
case: sp => b d.
rewrite /shrincs_prf_uniform_keys shrincs_stateful_schedule_split.
cbv beta iota delta [fst snd].
exact (@shrincs_prf_sample_table_cat
  (shrincs_fxmss_prf_queries pp b (uint U8 d) (shrincs_fxmss_schedule (b, d)))
  (shrincs_stateful_stateless_schedule pp)).
Qed.

(** Component freshness follows from the full both-path attempt log. *)
Lemma shrincs_stateful_log_fresh partner (log : seq shrincs_message)
    (forwarded : seq shrincs_fxmss_message) cm :
  {subset forwarded <= [seq shrincs_fxmss_rom_embed_message partner m | m <- log]} ->
  cm \notin log -> shrincs_fxmss_rom_embed_message partner cm \notin forwarded.
Proof.
move=> hsub hf.
apply/negP=> hm.
have he := hsub _ hm.
move/mapP: he => [m hm' he].
have hc := @shrincs_fxmss_rom_embed_message_inj partner cm m he.
by subst cm; rewrite hm' in hf.
Qed.

Definition shrincs_stateful_uniform_keys pp :=
  shrincs_prf_sample_table (shrincs_stateful_stateless_schedule pp).

Lemma shrincs_stateful_log_subset_cons partner log forwarded cm :
  {subset forwarded <= [seq shrincs_fxmss_rom_embed_message partner m | m <- log]} ->
  {subset (shrincs_fxmss_rom_embed_message partner cm :: forwarded) <=
    [seq shrincs_fxmss_rom_embed_message partner m | m <- cm :: log]}.
Proof.
move=> hs m.
rewrite /= !in_cons => /orP [he|hm].
- by rewrite he.
- by rewrite (hs _ hm) orbT.
Qed.

Lemma shrincs_stateful_log_subset_local partner log
    (forwarded : seq shrincs_fxmss_message) cm :
  {subset forwarded <= [seq shrincs_fxmss_rom_embed_message partner m | m <- log]} ->
  {subset forwarded <=
    [seq shrincs_fxmss_rom_embed_message partner m | m <- cm :: log]}.
Proof.
move=> hs m hm.
by rewrite /= in_cons (hs _ hm) orbT.
Qed.

(** The combined random function restricts to the internal stateful cache
    and the router's stateless cache, with the public seed fixed by GEN. *)
Definition shrincs_stateful_randomizers_rel pp
    (shared : chMap (kh_M shrincs_khf_prf_msg) (bytes 16))
    (sf : chMap (shrincs_fxmss_coord × shrincs_fxmss_bytes) (bytes 16))
    (sl : chMap (kh_M shrincs_khf_prf_msg) (bytes 16)) : Prop :=
  (forall a m, getm shared (shrincs_fxmss_prf_msg_input pp a m) = getm sf (a,m)) /\
  (forall r m, getm shared (shrincs_slh_prf_msg_input r m) =
    getm sl (shrincs_slh_prf_msg_input r m)).

Lemma shrincs_stateful_randomizers_empty pp :
  shrincs_stateful_randomizers_rel pp emptym emptym emptym.
Proof. by split=> *; rewrite !emptymE. Qed.

Lemma shrincs_stateful_randomizers_set_sf pp shared sf sl a m r :
  shrincs_stateful_randomizers_rel pp shared sf sl ->
  shrincs_stateful_randomizers_rel pp
    (setm shared (shrincs_fxmss_prf_msg_input pp a m) r)
    (setm sf (a,m) r) sl.
Proof.
move=> [hsf hsl]; split.
- move=> a' m'.
  have he : (shrincs_fxmss_prf_msg_input pp a' m' ==
      shrincs_fxmss_prf_msg_input pp a m) = ((a',m') == (a,m)).
  { apply/idP/idP=> /eqP he; apply/eqP.
    - have hi := @shrincs_fxmss_prf_msg_input_inj pp a' m' pp a m he.
      exact: (congr1 snd hi).
    - by case: he => -> ->. }
  rewrite !setmE he.
  by case: ((a',m') == (a,m)); rewrite // hsf.
- move=> r' m'.
  have hn : (shrincs_slh_prf_msg_input r' m' ==
      shrincs_fxmss_prf_msg_input pp a m) = false.
  { apply/negbTE/negP=> /eqP he.
    exact: (@shrincs_prf_msg_paths_disjoint pp a m r' m' (esym he)). }
  by rewrite setmE hn hsl.
Qed.

Lemma shrincs_stateful_randomizers_set_sl pp shared sf sl opt m r :
  shrincs_stateful_randomizers_rel pp shared sf sl ->
  shrincs_stateful_randomizers_rel pp
    (setm shared (shrincs_slh_prf_msg_input opt m) r) sf
    (setm sl (shrincs_slh_prf_msg_input opt m) r).
Proof.
move=> [hsf hsl]; split.
- move=> a' m'.
  have hn : (shrincs_fxmss_prf_msg_input pp a' m' ==
      shrincs_slh_prf_msg_input opt m) = false.
  { apply/negbTE/negP=> /eqP he.
    exact: (@shrincs_prf_msg_paths_disjoint pp a' m' opt m he). }
  by rewrite setmE hn hsf.
- move=> r' m'.
  rewrite !setmE.
  by case: (shrincs_slh_prf_msg_input r' m' == shrincs_slh_prf_msg_input opt m);
    rewrite // hsl.
Qed.

Lemma shrincs_stateful_uniform_keys_valid (L : Locations) (I : Interface) pp :
  ValidCode L I (shrincs_stateful_uniform_keys pp).
Proof.
rewrite /shrincs_stateful_uniform_keys /shrincs_prf_sample_table.
eapply valid_bind.
- exact: sample_seq_valid.
- move=> xs; exact: valid_ret.
Qed.
#[export] Existing Instance shrincs_stateful_uniform_keys_valid.

Local Lemma shrincs_stateful_table_absent ms ys m :
  m \notin ms -> getm (shrincs_prf_table ms ys) m = None.
Proof.
elim: ms ys => [|x xs ih] [|y ys]; try by [].
rewrite in_cons negb_or => /andP [hne hrest].
cbn [shrincs_prf_table].
by rewrite setmE (negbTE hne) (ih ys hrest).
Qed.

Local Lemma shrincs_stateful_table_nth ms ys m0 y0 j :
  uniq ms -> size ms = size ys -> j < size ms ->
  getm (shrincs_prf_table ms ys) (nth m0 ms j) = Some (nth y0 ys j).
Proof.
elim: ms ys j => [|x xs ih] [|y ys] [|j] //=.
- by move=> _ _ _; rewrite setmE eqxx.
- move/andP=> [hx hu] /eqP.
  rewrite eqSS => /eqP hs hj.
  have hn : nth m0 xs j != x.
  { apply/negP => /eqP he.
    have hm := mem_nth m0 hj.
    by rewrite he (negbTE hx) in hm. }
  rewrite setmE (negbTE hn).
  exact: ih hu hs hj.
Qed.

Local Lemma shrincs_stateful_leaf_input_absent pp b d a x j ys :
  a != x -> j < wots_c_chain_count ->
  getm (shrincs_prf_table
    [seq shrincs_fxmss_prf_input pp x b d k | k <- iota 0 wots_c_chain_count] ys)
    (shrincs_fxmss_prf_input pp a b d j) = None.
Proof.
move=> hax hj.
apply: shrincs_stateful_table_absent.
apply/negP => /mapP [k hk he].
move: hk; rewrite mem_iota add0n => /andP [_ hk].
have hi := @shrincs_fxmss_prf_input_inj pp pp a x b d j k hj hk he.
have ha := congr1 (fun z => z.2.1) hi.
change (a = x) in ha.
by rewrite ha eqxx in hax.
Qed.

Local Lemma shrincs_stateful_leaf_input_lookup pp b d a ys j :
  size ys = wots_c_chain_count -> j < wots_c_chain_count ->
  getm (shrincs_prf_table
    [seq shrincs_fxmss_prf_input pp a b d k | k <- iota 0 wots_c_chain_count] ys)
    (shrincs_fxmss_prf_input pp a b d j) = Some (nth (zeros 16) ys j).
Proof.
move=> hs hj.
have hu : uniq [seq shrincs_fxmss_prf_input pp a b d k |
    k <- iota 0 wots_c_chain_count].
{ have hinj : {in iota 0 wots_c_chain_count &,
      injective (fun k => shrincs_fxmss_prf_input pp a b d k)}.
  { move=> k l hk hl he.
    move: hk hl; rewrite !mem_iota !add0n => /andP [_ hk] /andP [_ hl].
    have hi := @shrincs_fxmss_prf_input_inj pp pp a a b d k l hk hl he.
    exact: (congr1 (fun z => z.2.2) hi). }
  by rewrite (map_inj_in_uniq hinj) iota_uniq. }
have ht := @shrincs_stateful_table_nth
  [seq shrincs_fxmss_prf_input pp a b d k | k <- iota 0 wots_c_chain_count]
  ys (shrincs_fxmss_prf_input pp a b d 0) (zeros 16) j hu.
rewrite size_map size_iota hs in ht.
have he := ht erefl hj.
rewrite (nth_map 0) ?size_iota // nth_iota // add0n in he.
Qed.

(** Flatten the internal per-leaf keys at their shared PRF inputs. *)
Fixpoint shrincs_stateful_flat_keys pp b d (addresses : seq shrincs_fxmss_coord)
    (keys : shrincs_fxmss_key_table) : shrincs_prf_key_table :=
  if addresses is a :: rest then
    unionm (shrincs_prf_table
      [seq shrincs_fxmss_prf_input pp a b d j | j <- iota 0 wots_c_chain_count]
      (odflt [::] (getm keys a)))
      (shrincs_stateful_flat_keys pp b d rest keys)
  else emptym.

Lemma shrincs_stateful_flat_keys_lookup pp b d addresses keys a j :
  a \in addresses ->
  size (odflt [::] (getm keys a)) = wots_c_chain_count ->
  j < wots_c_chain_count ->
  getm (shrincs_stateful_flat_keys pp b d addresses keys)
    (shrincs_fxmss_prf_input pp a b d j) =
    Some (nth (zeros 16) (odflt [::] (getm keys a)) j).
Proof.
elim: addresses => [|x rest ih]; first by rewrite in_nil.
rewrite in_cons => /orP [/eqP ->|ha] hs hj.
- cbn [shrincs_stateful_flat_keys].
  by rewrite unionmE (shrincs_stateful_leaf_input_lookup _ _ _ _ _ _ hs hj).
- case: (eqVneq a x) => [he|hne].
  + subst x.
    cbn [shrincs_stateful_flat_keys].
    by rewrite unionmE (shrincs_stateful_leaf_input_lookup _ _ _ _ _ _ hs hj).
  + cbn [shrincs_stateful_flat_keys].
    rewrite unionmE (shrincs_stateful_leaf_input_absent _ _ _ _ _ _ _ hne hj).
    exact: ih ha hs hj.
Qed.

Lemma shrincs_stateful_flat_keys_reindex pp b d addresses keys a :
  a \in addresses ->
  size (odflt [::] (getm keys a)) = wots_c_chain_count ->
  shrincs_prf_stateful_keys pp b d
    (shrincs_stateful_flat_keys pp b d addresses keys) a =
    odflt [::] (getm keys a).
Proof.
move=> ha hs.
rewrite /shrincs_prf_stateful_keys.
have he : [seq shrincs_prf_lookup (shrincs_stateful_flat_keys pp b d addresses keys)
    (shrincs_fxmss_prf_input pp a b d j) | j <- iota 0 wots_c_chain_count] =
    [seq nth (zeros 16) (odflt [::] (getm keys a)) j |
      j <- iota 0 wots_c_chain_count].
{ apply/eq_in_map => j.
  rewrite mem_iota add0n => /andP [_ hj].
  by rewrite /shrincs_prf_lookup
    (shrincs_stateful_flat_keys_lookup _ _ _ _ _ _ _ ha hs hj). }
rewrite he -hs.
by rewrite map_nth_iota0 // take_size.
Qed.

Lemma shrincs_stateful_flat_keys_root pp b d keys :
  shrincs_fxmss_structure_legal b d ->
  known_message_keys_total (shrincs_fxmss_schedule (b,d)) keys ->
  shrincs_fxmss_node shrincs_fxmss_sha256
    (shrincs_prf_stateful_keys pp b (uint U8 d)
      (shrincs_stateful_flat_keys pp b (uint U8 d) (shrincs_fxmss_schedule (b,d)) keys))
    (uint U64 0) (uint U8 255) pp b (uint U8 d) =
  shrincs_fxmss_node shrincs_fxmss_sha256
    (fun a => odflt [::] (getm keys a))
    (uint U64 0) (uint U8 255) pp b (uint U8 d).
Proof.
move=> hl hk.
apply: shrincs_fxmss_prf_root_congr hl _.
move=> a ha.
have hs := @known_message_keys_total_lookup _ _ a hk ha.
exact: shrincs_stateful_flat_keys_reindex ha hs.
Qed.

Lemma shrincs_stateful_flat_keys_sign pp b d keys q a md :
  shrincs_fxmss_select_leaf b d q = Some a ->
  known_message_keys_total (shrincs_fxmss_schedule (b,d)) keys ->
  shrincs_fxmss_sign shrincs_fxmss_sha256 md
    (shrincs_prf_stateful_keys pp b (uint U8 d)
      (shrincs_stateful_flat_keys pp b (uint U8 d) (shrincs_fxmss_schedule (b,d)) keys))
    a.2 a.1 pp b (uint U8 d) =
  shrincs_fxmss_sign shrincs_fxmss_sha256 md
    (fun x => odflt [::] (getm keys x)) a.2 a.1 pp b (uint U8 d).
Proof.
move=> ha hk.
apply: shrincs_fxmss_prf_sign_selected_congr ha _.
move=> x hx.
have hs := @known_message_keys_total_lookup _ _ x hk hx.
exact: shrincs_stateful_flat_keys_reindex hx hs.
Qed.

(** Stateless address tags cannot observe any entry of the stateful block. *)
Lemma shrincs_stateful_flat_keys_stateless_absent pp b d addresses keys pp' addr :
  getm (shrincs_stateful_flat_keys pp b d addresses keys)
    (shrincs_slh_prf_address_input pp' addr) = None.
Proof.
elim: addresses => [|a rest ih]; first reflexivity.
cbn [shrincs_stateful_flat_keys].
have hn : getm (shrincs_prf_table
    [seq shrincs_fxmss_prf_input pp a b d j | j <- iota 0 wots_c_chain_count]
    (odflt [::] (getm keys a))) (shrincs_slh_prf_address_input pp' addr) = None.
{ apply: shrincs_stateful_table_absent.
  apply/negP => /mapP [j hj he].
  clear ih.
  case: addr he => [[[[[l t] tag] k] x] y].
  rewrite /shrincs_slh_prf_address_input.
  case: ifP => ht he.
  - exact: (@shrincs_prf_sf_wots_disjoint pp pp' a b d j _ _ _ _ (esym he)).
  - exact: (@shrincs_prf_sf_fors_disjoint pp pp' a b d j _ _ _ _ (esym he)). }
by rewrite unionmE hn ih.
Qed.

Lemma shrincs_stateful_stateless_reindex_union pp b d addresses keys sl sl_addresses :
  shrincs_slh_reindex_table pp
    (unionm (shrincs_stateful_flat_keys pp b d addresses keys) sl) sl_addresses =
    shrincs_slh_reindex_table pp sl sl_addresses.
Proof.
elim: sl_addresses => [|a rest ih]; first reflexivity.
cbn [shrincs_slh_reindex_table].
by rewrite unionmE shrincs_stateful_flat_keys_stateless_absent ih.
Qed.

Lemma shrincs_stateful_stateful_keys_union pp b d addresses keys sl a :
  a \in addresses ->
  size (odflt [::] (getm keys a)) = wots_c_chain_count ->
  shrincs_prf_stateful_keys pp b d
    (unionm (shrincs_stateful_flat_keys pp b d addresses keys) sl) a =
    odflt [::] (getm keys a).
Proof.
move=> ha hs.
rewrite -(@shrincs_stateful_flat_keys_reindex pp b d addresses keys a ha hs).
rewrite /shrincs_prf_stateful_keys.
apply/eq_in_map => j.
rewrite mem_iota add0n => /andP [_ hj].
by rewrite /shrincs_prf_lookup unionmE
  (shrincs_stateful_flat_keys_lookup _ _ _ _ _ _ _ ha hs hj).
Qed.

Lemma shrincs_stateful_stateful_root_union pp b d keys sl :
  shrincs_fxmss_structure_legal b d ->
  known_message_keys_total (shrincs_fxmss_schedule (b,d)) keys ->
  shrincs_fxmss_node shrincs_fxmss_sha256
    (shrincs_prf_stateful_keys pp b (uint U8 d)
      (unionm (shrincs_stateful_flat_keys pp b (uint U8 d)
        (shrincs_fxmss_schedule (b,d)) keys) sl))
    (uint U64 0) (uint U8 255) pp b (uint U8 d) =
  shrincs_fxmss_node shrincs_fxmss_sha256
    (fun a => odflt [::] (getm keys a))
    (uint U64 0) (uint U8 255) pp b (uint U8 d).
Proof.
move=> hl hk.
apply: shrincs_fxmss_prf_root_congr hl _.
move=> a ha.
have hs := @known_message_keys_total_lookup _ _ a hk ha.
exact: shrincs_stateful_stateful_keys_union ha hs.
Qed.

Lemma shrincs_stateful_stateful_sign_union pp b d keys sl q a md :
  shrincs_fxmss_select_leaf b d q = Some a ->
  known_message_keys_total (shrincs_fxmss_schedule (b,d)) keys ->
  shrincs_fxmss_sign shrincs_fxmss_sha256 md
    (shrincs_prf_stateful_keys pp b (uint U8 d)
      (unionm (shrincs_stateful_flat_keys pp b (uint U8 d)
        (shrincs_fxmss_schedule (b,d)) keys) sl))
    a.2 a.1 pp b (uint U8 d) =
  shrincs_fxmss_sign shrincs_fxmss_sha256 md
    (fun x => odflt [::] (getm keys x)) a.2 a.1 pp b (uint U8 d).
Proof.
move=> ha hk.
apply: shrincs_fxmss_prf_sign_selected_congr ha _.
move=> x hx.
have hs := @known_message_keys_total_lookup _ _ x hk hx.
exact: shrincs_stateful_stateful_keys_union hx hs.
Qed.

Lemma shrincs_stateful_stateless_keys_union pp b d addresses keys sl :
  shrincs_prf_stateless_keys pp
    (unionm (shrincs_stateful_flat_keys pp b d addresses keys) sl) =
    shrincs_prf_stateless_keys pp sl.
Proof.
rewrite /shrincs_prf_stateless_keys.
apply: shrincs_stateful_stateless_reindex_union.
Qed.

Lemma shrincs_stateful_public_key_union pp b d keys sl :
  shrincs_fxmss_structure_legal b d ->
  known_message_keys_total (shrincs_fxmss_schedule (b,d)) keys ->
  shrincs_prf_public_key pp b d
    (unionm (shrincs_stateful_flat_keys pp b (uint U8 d)
      (shrincs_fxmss_schedule (b,d)) keys) sl) =
  omap (fun sf_root : bytes 16 => [tuple of pp ++
    shrincs_slh_xmss_node shrincs_slh_table pp (shrincs_prf_stateless_keys pp sl)
      (4,0,0) slh_xmss_height 0 ++ sf_root])
    (shrincs_fxmss_node shrincs_fxmss_sha256
      (fun a => odflt [::] (getm keys a))
      (uint U64 0) (uint U8 255) pp b (uint U8 d)).
Proof.
move=> hl hk.
rewrite /shrincs_prf_public_key shrincs_stateful_stateless_keys_union.
rewrite (shrincs_stateful_stateful_root_union _ _ _ _ _ hl hk).
by case: (shrincs_fxmss_node shrincs_fxmss_sha256
  (fun a => odflt [::] (getm keys a))
  (uint U64 0) (uint U8 255) pp b (uint U8 d)).
Qed.

Lemma shrincs_stateful_stateless_signature_union pp sl_root sf_root b d
    addresses keys sl random cm :
  shrincs_prf_stateless_signature pp sl_root sf_root
    (unionm (shrincs_stateful_flat_keys pp b d addresses keys) sl) random cm =
  shrincs_prf_stateless_signature pp sl_root sf_root sl random cm.
Proof.
rewrite /shrincs_prf_stateless_signature.
rewrite shrincs_stateful_stateless_keys_union.
reflexivity.
Qed.

Lemma shrincs_stateful_stateful_signature_union pp b d keys sl q a r md :
  shrincs_fxmss_select_leaf b d q = Some a ->
  known_message_keys_total (shrincs_fxmss_schedule (b,d)) keys ->
  shrincs_prf_stateful_signature pp b d
    (unionm (shrincs_stateful_flat_keys pp b (uint U8 d)
      (shrincs_fxmss_schedule (b,d)) keys) sl) a r md =
  match shrincs_fxmss_sign shrincs_fxmss_sha256 md
    (fun x => odflt [::] (getm keys x)) a.2 a.1 pp b (uint U8 d) with
  | Some sg => shrincs_sf_encode a.1 r a.2 sg
  | None => None
  end.
Proof.
move=> ha hk.
rewrite /shrincs_prf_stateful_signature
  (shrincs_stateful_stateful_sign_union _ _ _ _ _ _ _ _ ha hk).
reflexivity.
Qed.

Lemma shrincs_stateful_flat_keys_set_absent pp b d addresses keys a xs :
  a \notin addresses ->
  shrincs_stateful_flat_keys pp b d addresses (setm keys a xs) =
    shrincs_stateful_flat_keys pp b d addresses keys.
Proof.
elim: addresses => [|x rest ih]; first reflexivity.
rewrite in_cons negb_or => /andP [hne hrest].
cbn [shrincs_stateful_flat_keys].
rewrite setmE eq_sym (negbTE hne) (ih hrest).
reflexivity.
Qed.

Lemma shrincs_stateful_flat_keys_cons pp b d rest keys a xs :
  a \notin rest ->
  shrincs_stateful_flat_keys pp b d (a :: rest) (setm keys a xs) =
    unionm (shrincs_prf_table
      [seq shrincs_fxmss_prf_input pp a b d j | j <- iota 0 wots_c_chain_count] xs)
      (shrincs_stateful_flat_keys pp b d rest keys).
Proof.
move=> ha.
cbn [shrincs_stateful_flat_keys].
by rewrite setmE eqxx (shrincs_stateful_flat_keys_set_absent _ _ _ _ _ _ _ ha).
Qed.

Lemma shrincs_stateful_sample_flat pp b d addresses :
  uniq addresses ->
  shrincs_prf_sample_table (shrincs_fxmss_prf_queries pp b d addresses) =
    (keys ← shrincs_fxmss_sample_keys shrincs_fxmss_sha256 addresses ;;
     ret (shrincs_stateful_flat_keys pp b d addresses keys)).
Proof.
elim: addresses => [|a rest ih]; first reflexivity.
move/andP=> [ha hu].
rewrite shrincs_fxmss_prf_queries_cons shrincs_prf_sample_table_cat.
have hs (P : shrincs_fxmss_params) x xs :
    shrincs_fxmss_sample_keys P (x :: xs) =
    (ys ← sample_seq (shrincs_fxmss_secret_dist P) wots_c_chain_count ;;
     keys ← shrincs_fxmss_sample_keys P xs ;; ret (setm keys x ys)) by reflexivity.
rewrite hs.
have ht ms : shrincs_prf_sample_table ms =
    (ys ← sample_seq (kh_dN shrincs_khf_prf) (size ms) ;;
     ret (shrincs_prf_table ms ys)) by reflexivity.
rewrite (ht [seq shrincs_fxmss_prf_input pp a b d j | j <- iota 0 wots_c_chain_count])
  size_map size_iota.
have hd : kh_dN shrincs_khf_prf =
    shrincs_fxmss_secret_dist shrincs_fxmss_sha256 by reflexivity.
rewrite hd (ih hu).
(* Abstract the common leaf draw before reassociating binds; unfolding the
   concrete byte sampler here needlessly expands all 32 chain starts. *)
set draw := sample_seq (shrincs_fxmss_secret_dist shrincs_fxmss_sha256)
  wots_c_chain_count.
clearbody draw.
rewrite !bind_assoc.
apply: bind_cong; first reflexivity.
apply: functional_extensionality => xs.
cbn [bind].
rewrite !bind_assoc.
apply: bind_cong; first reflexivity.
apply: functional_extensionality => keys.
cbn [bind].
by rewrite shrincs_stateful_flat_keys_cons.
Qed.

(** Couple leaf sampling while retaining the length of every sampled key. *)
Lemma shrincs_stateful_sample_keys_couple (B : choiceType)
    (P : shrincs_fxmss_params) addresses (pre : precond) (post : postcond B B)
    (k0 k1 : shrincs_fxmss_key_table -> raw_code B) :
  (forall keys, known_message_keys_total addresses keys ->
    ⊢ ⦃ pre ⦄ k0 keys ≈ k1 keys ⦃ post ⦄) ->
  ⊢ ⦃ pre ⦄
    keys ← shrincs_fxmss_sample_keys P addresses ;; k0 keys ≈
    keys ← shrincs_fxmss_sample_keys P addresses ;; k1 keys
  ⦃ post ⦄.
Proof.
elim: addresses k0 k1 => [|a rest ih] k0 k1 hk.
- exact: (hk emptym isT).
- have hs x xs : shrincs_fxmss_sample_keys P (x :: xs) =
      (ys ← sample_seq (shrincs_fxmss_secret_dist P) wots_c_chain_count ;;
       keys ← shrincs_fxmss_sample_keys P xs ;; ret (setm keys x ys)) by reflexivity.
  set draw := sample_seq (shrincs_fxmss_secret_dist P) wots_c_chain_count.
  fold draw in hs.
  have hdraw := @r_sample_seq_size (bytes 16) (shrincs_fxmss_secret_dist P)
    B wots_c_chain_count pre post.
  fold draw in hdraw.
  clearbody draw.
  rewrite !hs !bind_assoc.
  apply: hdraw => xs hxs.
  rewrite !bind_assoc.
  cbn [bind].
  apply: ih => keys hkeys.
  apply: hk.
  exact: known_message_keys_total_set hkeys hxs.
Qed.

(** The routed suffix observes the public seed, stateful root and shape,
    but never the setup partner stored between those fields. *)
Definition shrincs_stateful_partner_view (st : shrincs_fxmss_state) :=
  (st.1.1.1, st.1.2, st.2).
Definition shrincs_stateful_partner_private : Locations :=
  [fmap shrincs_fxmss_st_loc].
Definition shrincs_stateful_partner_inv : precond :=
  heap_ignore shrincs_stateful_partner_private ⋊ rel_app
    [:: (lhs, shrincs_fxmss_st_loc); (rhs, shrincs_fxmss_st_loc)]
    (fun st0 st1 => omap shrincs_stateful_partner_view st0 =
      omap shrincs_stateful_partner_view st1).
Definition shrincs_stateful_partner_suffix_locs : Locations := [fmap
  shrincs_fxmss_ks_loc; shrincs_fxmss_kp_loc; shrincs_fxmss_keys_loc;
  shrincs_fxmss_log_loc; shrincs_fxmss_scnt_loc; shrincs_fxmss_hcnt_loc;
  shrincs_fxmss_next_loc; shrincs_fxmss_done_loc; shrincs_fxmss_rom_loc;
  shrincs_fxmss_sd_loc; shrincs_fxmss_rt_loc].

Lemma shrincs_stateful_partner_put (l : Location) (v : l) :
  l.1 != shrincs_fxmss_st_loc.1 -> put_pre_cond l v shrincs_stateful_partner_inv.
Proof.
move=> hl.
unfold shrincs_stateful_partner_inv.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
apply: put_pre_cond_rel_app.
by rewrite /= !in_cons orbF orbb.
Qed.

Lemma shrincs_stateful_partner_refl (T : choiceType) (c : raw_code T)
    (vc : ValidCode shrincs_stateful_partner_suffix_locs emptym c) :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateful_partner_inv (s0,s1) ⦄ c ≈ c
  ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\ shrincs_stateful_partner_inv (s0,s1) ⦄.
Proof.
apply: (r_reflexivity_alt shrincs_stateful_partner_inv _ vc).
- move=> l hl s0 s1 [hi hr].
  apply: hi.
  by rewrite /shrincs_stateful_partner_private; fmap_invert hl; fmap_solve.
- move=> l v hl.
  apply: shrincs_stateful_partner_put.
  by fmap_invert hl.
Qed.

Lemma shrincs_stateful_partner_sign Q bit cm :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateful_partner_inv (s0,s1) ⦄
    resolve (G_forge_randomized shrincs_fxmss_sha256 Q bit)
      (mkopsig shrincs_fxmss_op_sign shrincs_fxmss_message
        ('option shrincs_fxmss_bytes)) cm ≈
    resolve (G_forge_randomized shrincs_fxmss_sha256 Q bit)
      (mkopsig shrincs_fxmss_op_sign shrincs_fxmss_message
        ('option shrincs_fxmss_bytes)) cm
  ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\ shrincs_stateful_partner_inv (s0,s1) ⦄.
Proof.
rewrite /G_forge_randomized /G_forge /resolve /= coerce_kleisliE.
eapply r_get_remember_lhs => st0.
eapply r_get_remember_rhs => st1.
eapply (r_fact (omap shrincs_stateful_partner_view st0 =
  omap shrincs_stateful_partner_view st1)).
- move=> s0 s1 [[hi h0] h1].
  have he := proj2 hi.
  rewrite /rel_app /get_side /= in he.
  rewrite /rem_inv /get_side /= in h0 h1.
  by rewrite h0 h1 in he.
- move=> he.
  case: st0 he => [[[[pp0 partner0] root0] sp0]|];
    case: st1 => [[[[pp1 partner1] root1] sp1]|] => he.
  2,3: discriminate.
  2: exact: r_fail.
  change (Some (pp0, root0, sp0) = Some (pp1, root1, sp1)) in he.
  case: he => <- <- <-.
  ssprove_code_simpl.
  cbn [shrincs_fxmss_lookup_keys fst snd].
  eapply rpre_weaken_rule with
    (pre := fun '(s0,s1) => shrincs_stateful_partner_inv (s0,s1)).
  2: by move=> s0 s1 [[hi h0] h1].
  lazymatch goal with |- ⊢ ⦃ _ ⦄ ?c ≈ _ ⦃ _ ⦄ =>
    have hv : ValidCode shrincs_stateful_partner_suffix_locs emptym c
      by ssprove_valid end.
  apply: (r_reflexivity_alt shrincs_stateful_partner_inv _ hv).
  + move=> l hl s0 s1 [hi hr].
    apply: hi.
    by rewrite /shrincs_stateful_partner_private; fmap_invert hl; fmap_solve.
  + move=> l v hl.
    apply: shrincs_stateful_partner_put.
    by fmap_invert hl.
Qed.

Lemma shrincs_stateful_partner_hash Q bit x :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateful_partner_inv (s0,s1) ⦄
    resolve (G_forge_randomized shrincs_fxmss_sha256 Q bit)
      (mkopsig shrincs_fxmss_op_hash shrincs_fxmss_hmsg_input
        ('option (bytes 32))) x ≈
    resolve (G_forge_randomized shrincs_fxmss_sha256 Q bit)
      (mkopsig shrincs_fxmss_op_hash shrincs_fxmss_hmsg_input
        ('option (bytes 32))) x
  ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\ shrincs_stateful_partner_inv (s0,s1) ⦄.
Proof.
rewrite /G_forge_randomized /G_forge /resolve /= coerce_kleisliE.
apply: shrincs_stateful_partner_refl.
Qed.

Lemma shrincs_stateful_partner_forge Q bit candidate :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateful_partner_inv (s0,s1) ⦄
    resolve (G_forge_randomized shrincs_fxmss_sha256 Q bit)
      shrincs_fxmss_forge_op candidate ≈
    resolve (G_forge_randomized shrincs_fxmss_sha256 Q bit)
      shrincs_fxmss_forge_op candidate
  ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\ shrincs_stateful_partner_inv (s0,s1) ⦄.
Proof.
case: candidate => cm sg.
rewrite /G_forge_randomized resolve_forge /shrincs_fxmss_forge_body.
eapply r_get_remember_lhs => st0.
eapply r_get_remember_rhs => st1.
eapply (r_fact (omap shrincs_stateful_partner_view st0 =
  omap shrincs_stateful_partner_view st1)).
- move=> s0 s1 [[hi h0] h1].
  have he := proj2 hi.
  rewrite /rel_app /get_side /= in he.
  rewrite /rem_inv /get_side /= in h0 h1.
  by rewrite h0 h1 in he.
- move=> he.
  case: st0 he => [[[[pp0 partner0] root0] sp0]|];
    case: st1 => [[[[pp1 partner1] root1] sp1]|] => he.
  2,3: discriminate.
  2: {
    ssprove_code_simpl.
    eapply rpre_weaken_rule with
      (pre := fun '(s0,s1) => shrincs_stateful_partner_inv (s0,s1)).
    2: by move=> s0 s1 [[hi h0] h1].
    apply: shrincs_stateful_partner_refl.
  }
  change (Some (pp0, root0, sp0) = Some (pp1, root1, sp1)) in he.
  case: he => <- <- <-.
  ssprove_code_simpl.
  cbn [fst snd].
  eapply rpre_weaken_rule with
    (pre := fun '(s0,s1) => shrincs_stateful_partner_inv (s0,s1)).
  2: by move=> s0 s1 [[hi h0] h1].
  apply: shrincs_stateful_partner_refl.
  unfold shrincs_fxmss_lookup.
  ssprove_valid.
  fold @bind.
  ssprove_valid.
Qed.

Lemma shrincs_stateful_partner_initial h pp root sp partner0 partner1 :
  shrincs_stateful_partner_inv
    (set_heap h shrincs_fxmss_st_loc (Some ((pp, partner0, root), sp)),
     set_heap h shrincs_fxmss_st_loc (Some ((pp, partner1, root), sp))).
Proof.
split.
- apply: heap_ignore_set_l;
    first by rewrite /shrincs_stateful_partner_private mem_domm.
  apply: heap_ignore_set_r;
    first by rewrite /shrincs_stateful_partner_private mem_domm.
  by move=> l hl.
- rewrite /rel_app /get_side /= !get_set_heap_eq.
  reflexivity.
Qed.

Definition shrincs_stateful_gen_body (sp : shrincs_setup) : raw_code (bytes 48) :=
  #assert shrincs_setup_valid sp ;;
  st ← get shrincs_stateful_st_loc ;;
  #assert ~~ isSome st ;;
  done ← get shrincs_stateful_done_loc ;;
  #assert ~~ done ;;
  sf_pk ← call [ shrincs_fxmss_op_gen ] :
    { shrincs_fxmss_setup ~> bytes 48 } (sp, zeros 16) ;;
  let pp := slice sf_pk 0 16 in
  table ← shrincs_stateful_uniform_keys pp ;;
  let keys := shrincs_prf_stateless_keys pp table in
  let sl_root := shrincs_slh_xmss_node shrincs_slh_table pp keys
    (4, 0, 0) slh_xmss_height 0 in
  let pk := [tuple of pp ++ sl_root ++ slice sf_pk 32 16] in
  #put shrincs_stateful_st_loc := Some (table, pk) ;;
  ret pk.

Definition shrincs_stateful_randomizer (input : kh_M shrincs_khf_prf_msg) :
    raw_code (bytes 16) :=
  table ← get shrincs_stateful_randomizers_loc ;;
  match getm table input with
  | Some r => ret r
  | None =>
      r ← dBytes 16 ;;
      #put shrincs_stateful_randomizers_loc := setm table input r ;;
      ret r
  end.

Definition shrincs_stateful_sign_body (hedged : bool) (q_s : nat)
    (request : shrincs_message × 'bool) : raw_code ('option shrincs_signature) :=
  st ← getSome shrincs_stateful_st_loc ;;
  done ← get shrincs_stateful_done_loc ;;
  #assert ~~ done ;;
  count ← get shrincs_stateful_scnt_loc ;;
  #assert count < q_s ;;
  #put shrincs_stateful_scnt_loc := count.+1 ;;
  log ← get shrincs_stateful_log_loc ;;
  #put shrincs_stateful_log_loc := request.1 :: log ;;
  if fxmss_sf_message_valid request.1 then
    let pp := slice st.2 0 16 in
    let sl_root := slice st.2 16 16 in
    let sf_root := slice st.2 32 16 in
    if request.2 then
      random ← shrincs_prf_msg_randomness hedged pp ;;
      r ← shrincs_stateful_randomizer (shrincs_slh_prf_msg_input random
        (shrincs_sf_bound_message request.1.2 request.1.1 sf_root)) ;;
      ret (Some (shrincs_prf_stateless_signature pp sl_root sf_root st.1 r request.1))
    else
      call [ shrincs_fxmss_op_sign ] :
        { shrincs_fxmss_message ~> 'option shrincs_fxmss_bytes }
        (shrincs_fxmss_rom_embed_message sl_root request.1)
  else ret None.

Definition shrincs_stateful_hash_body (q_h : nat) (x : fxmss_sf_hash_input) :
    raw_code ('option (bytes 32)) :=
  done ← get shrincs_stateful_done_loc ;;
  #assert ~~ done ;;
  count ← get shrincs_stateful_hcnt_loc ;;
  #assert count < q_h ;;
  #put shrincs_stateful_hcnt_loc := count.+1 ;;
  call [ shrincs_fxmss_op_hash ] :
    { shrincs_fxmss_hmsg_input ~> 'option (bytes 32) }
    (shrincs_fxmss_rom_route_query x).

Definition shrincs_stateful_candidate
    (candidate : shrincs_message × shrincs_signature) :
    raw_code (shrincs_fxmss_message × shrincs_fxmss_bytes) :=
  st ← getSome shrincs_stateful_st_loc ;;
  done ← get shrincs_stateful_done_loc ;;
  #assert ~~ done ;;
  #put shrincs_stateful_done_loc := true ;;
  log ← get shrincs_stateful_log_loc ;;
  let cm := shrincs_fxmss_rom_embed_message (slice st.2 16 16) candidate.1 in
  ret (cm, if fxmss_sf_message_valid candidate.1 &&
    (candidate.1 \notin log) && isSome (shrincs_sf_parse candidate.2)
    then candidate.2 else [::]).

Definition shrincs_stateful_forge_body candidate : raw_code 'bool :=
  terminal_measure (shrincs_fxmss_message × shrincs_fxmss_bytes)
    shrincs_fxmss_op_forge (shrincs_stateful_candidate candidate).

Definition shrincs_R_stateful (hedged : bool) (q_s q_h : nat) :
    package I_forge shrincs_prf_interface.
Proof.
notypeclasses refine [package shrincs_stateful_locations;
  [ path_rom.GEN ] : { shrincs_setup ~> bytes 48 } (sp) {
    shrincs_stateful_gen_body sp };
  [ path_rom.SIGN ] : { shrincs_message × 'bool ~> 'option shrincs_signature } (q) {
    shrincs_stateful_sign_body hedged q_s q };
  [ path_rom.HASH ] : { fxmss_sf_hash_input ~> 'option (bytes 32) } (x) {
    shrincs_stateful_hash_body q_h x };
  [ path_rom.FORGE ] : { shrincs_message × shrincs_signature ~> 'bool } (c) {
    shrincs_stateful_forge_body c }
].
ssprove_valid.
all: unfold shrincs_stateful_gen_body, shrincs_stateful_sign_body,
  shrincs_stateful_hash_body, shrincs_stateful_forge_body,
  shrincs_stateful_candidate, shrincs_stateful_randomizer, terminal_measure.
all: ssprove_valid.
exact: shrincs_stateful_uniform_keys_valid.
Defined.

Lemma shrincs_stateful_resolve_forge hedged q_s q_h candidate :
  resolve (shrincs_R_stateful hedged q_s q_h)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate =
  shrincs_stateful_forge_body candidate.
Proof. by rewrite /shrincs_R_stateful /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_stateful_terminal hedged q_s q_h (A : nom_package) :
  terminal_adversary (shrincs_message × shrincs_signature) path_rom.FORGE A ->
  shrincs_fxmss_terminal (A ∘ shrincs_R_stateful hedged q_s q_h)%sep.
Proof.
move=> hA.
apply: (terminal_adversary_link _ _ path_rom.FORGE _ _ _
  shrincs_stateful_candidate hA).
exact: shrincs_stateful_resolve_forge.
Qed.

(** The routed terminal adversary pays the existing stateful suffix once.
    The separate route simulation relates its input experiment to G2. *)
Lemma shrincs_stateful_suffix_bound hedged q_s q_h (A : nom_package)
    (VA : ValidPackage (loc A) shrincs_prf_interface A_export A)
    (hA : terminal_adversary (shrincs_message × shrincs_signature)
      path_rom.FORGE A) :
  let Q := shrincs_fxmss_resources_of q_s q_h in
  let B := (A ∘ shrincs_R_stateful hedged q_s q_h)%sep in
  (Pr' (B ∘ G_forge_randomized shrincs_fxmss_sha256 Q true)%sep true <=
    (shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R) +
    (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
      ((2 ^ 128)%nat)%:R +
    shrincs_fxmss_primitive_cost Q B)%R.
Proof.
pose B := (A ∘ shrincs_R_stateful hedged q_s q_h)%sep.
have vB : ValidPackage (loc B) I_forge A_export B := valid_adv_link VA.
have hB := @shrincs_stateful_terminal hedged q_s q_h A hA.
exact (@shrincs_fxmss_post_prf_bound
  (shrincs_fxmss_resources_of q_s q_h) B vB hB).
Qed.

(** The live simulation keeps the split keys and path-filtered leaf counter
    together. Unrelated writes preserve this location group independently. *)
Definition shrincs_stateful_sim_state
    (full : option shrincs_prf_state)
    (router : option (shrincs_prf_key_table × bytes 48))
    (internal : option shrincs_fxmss_state)
    (keys : shrincs_fxmss_key_table)
    (ks kp : option (bytes 16)) (next : nat) : Prop :=
  match full, router, internal with
  | None, None, None => next = 0
  | Some (table, (msgkey, (pk, (sp, n)))), Some (sl, rpk),
      Some ((pp, partner, root), isp) =>
      pk = rpk /\ sp = isp /\ n = next /\
      shrincs_fxmss_structure_legal sp.1 sp.2 /\
      slice pk 0 16 = pp /\ slice pk 32 16 = root /\
      table = unionm (shrincs_stateful_flat_keys pp sp.1 (uint U8 sp.2)
        (shrincs_fxmss_schedule sp) keys) sl /\
      known_message_keys_total (shrincs_fxmss_schedule sp) keys /\
      isSome ks /\ isSome kp
  | _, _, _ => False
  end.

Definition shrincs_stateful_sim_keys : precond :=
  rel_app [:: (lhs, shrincs_prf_st_loc); (rhs, shrincs_stateful_st_loc);
    (rhs, shrincs_fxmss_st_loc); (rhs, shrincs_fxmss_keys_loc);
    (rhs, shrincs_fxmss_ks_loc); (rhs, shrincs_fxmss_kp_loc);
    (rhs, shrincs_fxmss_next_loc)] shrincs_stateful_sim_state.

Lemma shrincs_stateful_sim_keys_put (l : Location) (v : l) :
  l.1 \notin [:: shrincs_prf_st_loc.1; shrincs_stateful_st_loc.1;
    shrincs_fxmss_st_loc.1; shrincs_fxmss_keys_loc.1;
    shrincs_fxmss_ks_loc.1; shrincs_fxmss_kp_loc.1;
    shrincs_fxmss_next_loc.1] ->
  put_pre_cond l v shrincs_stateful_sim_keys.
Proof.
move=> hl.
apply: put_pre_cond_rel_app.
exact: hl.
Qed.

Definition shrincs_stateful_sim_partner
    (router : option (shrincs_prf_key_table × bytes 48)) : bytes 16 :=
  if router is Some (_, pk) then slice pk 16 16 else zeros 16.

Definition shrincs_stateful_sim_logs : precond :=
  rel_app [:: (lhs, shrincs_prf_log_loc); (rhs, shrincs_stateful_log_loc);
    (rhs, shrincs_fxmss_log_loc); (rhs, shrincs_stateful_st_loc)]
    (fun log rlog forwarded st => log = rlog /\
      {subset forwarded <= [seq shrincs_fxmss_rom_embed_message
        (shrincs_stateful_sim_partner st) m | m <- log]} /\
      (st = None -> log = [::])).

Lemma shrincs_stateful_sim_logs_put (l : Location) (v : l) :
  l.1 \notin [:: shrincs_prf_log_loc.1; shrincs_stateful_log_loc.1;
    shrincs_fxmss_log_loc.1; shrincs_stateful_st_loc.1] ->
  put_pre_cond l v shrincs_stateful_sim_logs.
Proof.
move=> hl.
apply: put_pre_cond_rel_app.
exact: hl.
Qed.

Lemma shrincs_stateful_sim_logs_local s0 s1 cm :
  isSome (get_heap s1 shrincs_stateful_st_loc) ->
  shrincs_stateful_sim_logs (s0,s1) ->
  shrincs_stateful_sim_logs
    (set_heap s0 shrincs_prf_log_loc (cm :: get_heap s0 shrincs_prf_log_loc),
     set_heap s1 shrincs_stateful_log_loc
       (cm :: get_heap s1 shrincs_stateful_log_loc)).
Proof.
move=> hst.
rewrite /shrincs_stateful_sim_logs /rel_app /get_side.
cbn [fst snd].
rewrite !get_set_heap_eq !get_set_heap_neq //.
move=> [he [hs hc]]; split; first by rewrite he.
split; first exact: shrincs_stateful_log_subset_local hs.
move=> hn.
by rewrite hn in hst.
Qed.

Lemma shrincs_stateful_sim_logs_forward s0 s1 cm :
  isSome (get_heap s1 shrincs_stateful_st_loc) ->
  shrincs_stateful_sim_logs (s0,s1) ->
  shrincs_stateful_sim_logs
    (set_heap s0 shrincs_prf_log_loc (cm :: get_heap s0 shrincs_prf_log_loc),
     set_heap (set_heap s1 shrincs_stateful_log_loc
       (cm :: get_heap s1 shrincs_stateful_log_loc)) shrincs_fxmss_log_loc
       (shrincs_fxmss_rom_embed_message
         (shrincs_stateful_sim_partner (get_heap s1 shrincs_stateful_st_loc)) cm ::
        get_heap s1 shrincs_fxmss_log_loc)).
Proof.
move=> hst.
rewrite /shrincs_stateful_sim_logs /rel_app /get_side.
cbn [fst snd].
rewrite !get_set_heap_eq.
rewrite -> (get_set_heap_neq _ shrincs_fxmss_log_loc _
  shrincs_stateful_log_loc ltac:(reflexivity)).
rewrite get_set_heap_eq.
rewrite -> (get_set_heap_neq _ shrincs_fxmss_log_loc _
  shrincs_stateful_st_loc ltac:(reflexivity)).
rewrite -> (get_set_heap_neq _ shrincs_stateful_log_loc _
  shrincs_stateful_st_loc ltac:(reflexivity)).
move=> [he [hs hc]]; split; first by rewrite he.
split; first exact: shrincs_stateful_log_subset_cons hs.
move=> hn.
by rewrite hn in hst.
Qed.

Definition shrincs_stateful_sim_sign_count : precond :=
  rel_app [:: (lhs, path_rom.ps_scnt_loc); (rhs, shrincs_stateful_scnt_loc);
    (rhs, shrincs_fxmss_scnt_loc)]
    (fun total routed internal => total = routed /\ internal <= total).

Lemma shrincs_stateful_sim_sign_count_put (l : Location) (v : l) :
  l.1 \notin [:: path_rom.ps_scnt_loc.1; shrincs_stateful_scnt_loc.1;
    shrincs_fxmss_scnt_loc.1] ->
  put_pre_cond l v shrincs_stateful_sim_sign_count.
Proof.
move=> hl.
apply: put_pre_cond_rel_app.
exact: hl.
Qed.

Lemma shrincs_stateful_sim_sign_count_local s0 s1 :
  shrincs_stateful_sim_sign_count (s0,s1) ->
  shrincs_stateful_sim_sign_count
    (set_heap s0 path_rom.ps_scnt_loc (get_heap s0 path_rom.ps_scnt_loc).+1,
     set_heap s1 shrincs_stateful_scnt_loc
       (get_heap s1 shrincs_stateful_scnt_loc).+1).
Proof.
rewrite /shrincs_stateful_sim_sign_count /rel_app /get_side.
cbn [fst snd].
rewrite !get_set_heap_eq !get_set_heap_neq //.
move=> [he hb]; split; first by rewrite he.
exact: leqW hb.
Qed.

Lemma shrincs_stateful_sim_sign_count_forward s0 s1 :
  shrincs_stateful_sim_sign_count (s0,s1) ->
  shrincs_stateful_sim_sign_count
    (set_heap s0 path_rom.ps_scnt_loc (get_heap s0 path_rom.ps_scnt_loc).+1,
     set_heap (set_heap s1 shrincs_stateful_scnt_loc
       (get_heap s1 shrincs_stateful_scnt_loc).+1) shrincs_fxmss_scnt_loc
       (get_heap s1 shrincs_fxmss_scnt_loc).+1).
Proof.
rewrite /shrincs_stateful_sim_sign_count /rel_app /get_side.
cbn [fst snd].
rewrite !get_set_heap_eq.
rewrite -> (get_set_heap_neq _ shrincs_fxmss_scnt_loc _
  shrincs_stateful_scnt_loc ltac:(reflexivity)).
rewrite get_set_heap_eq.
move=> [he hb]; split; first by rewrite he.
by rewrite ltnS.
Qed.

Definition shrincs_stateful_sim_hash_count : precond :=
  rel_app [:: (lhs, path_rom.ps_hcnt_loc); (rhs, shrincs_stateful_hcnt_loc);
    (rhs, shrincs_fxmss_hcnt_loc)]
    (fun total routed internal => total = routed /\ total = internal).

Lemma shrincs_stateful_sim_hash_count_put (l : Location) (v : l) :
  l.1 \notin [:: path_rom.ps_hcnt_loc.1; shrincs_stateful_hcnt_loc.1;
    shrincs_fxmss_hcnt_loc.1] ->
  put_pre_cond l v shrincs_stateful_sim_hash_count.
Proof.
move=> hl.
apply: put_pre_cond_rel_app.
exact: hl.
Qed.

Lemma shrincs_stateful_sim_hash_count_charge s0 s1 :
  shrincs_stateful_sim_hash_count (s0,s1) ->
  shrincs_stateful_sim_hash_count
    (set_heap s0 path_rom.ps_hcnt_loc (get_heap s0 path_rom.ps_hcnt_loc).+1,
     set_heap (set_heap s1 shrincs_stateful_hcnt_loc
       (get_heap s1 shrincs_stateful_hcnt_loc).+1) shrincs_fxmss_hcnt_loc
       (get_heap s1 shrincs_fxmss_hcnt_loc).+1).
Proof.
rewrite /shrincs_stateful_sim_hash_count /rel_app /get_side.
cbn [fst snd].
rewrite !get_set_heap_eq.
rewrite -> (get_set_heap_neq _ shrincs_fxmss_hcnt_loc _
  shrincs_stateful_hcnt_loc ltac:(reflexivity)).
rewrite get_set_heap_eq.
by move=> [-> ->].
Qed.

Definition shrincs_stateful_sim_flags (done : bool) : precond :=
  rel_app [:: (lhs, path_rom.ps_done_loc); (rhs, shrincs_stateful_done_loc);
    (rhs, shrincs_fxmss_done_loc)]
    (fun full routed internal => full = done /\ routed = done /\ internal = done).

Lemma shrincs_stateful_sim_flags_put done (l : Location) (v : l) :
  l.1 \notin [:: path_rom.ps_done_loc.1; shrincs_stateful_done_loc.1;
    shrincs_fxmss_done_loc.1] ->
  put_pre_cond l v (shrincs_stateful_sim_flags done).
Proof.
move=> hl.
apply: put_pre_cond_rel_app.
exact: hl.
Qed.

Lemma shrincs_stateful_sim_flags_set done s0 s1 :
  shrincs_stateful_sim_flags done
    (set_heap s0 path_rom.ps_done_loc done,
     set_heap (set_heap s1 shrincs_stateful_done_loc done)
       shrincs_fxmss_done_loc done).
Proof.
rewrite /shrincs_stateful_sim_flags /rel_app /get_side.
cbn [fst snd].
rewrite !get_set_heap_eq.
rewrite -> (get_set_heap_neq _ shrincs_fxmss_done_loc _
  shrincs_stateful_done_loc ltac:(reflexivity)).
by rewrite get_set_heap_eq.
Qed.

Definition shrincs_stateful_sim_rom : precond :=
  rel_app [:: (lhs, shrincs_prf_rom_loc); (rhs, shrincs_fxmss_rom_loc)]
    shrincs_fxmss_rom_rom_rel.

Lemma shrincs_stateful_sim_rom_put (l : Location) (v : l) :
  l.1 \notin [:: shrincs_prf_rom_loc.1; shrincs_fxmss_rom_loc.1] ->
  put_pre_cond l v shrincs_stateful_sim_rom.
Proof.
move=> hl.
apply: put_pre_cond_rel_app.
exact: hl.
Qed.

Lemma shrincs_stateful_sim_rom_set s0 s1 x md :
  shrincs_stateful_sim_rom (s0,s1) -> fxmss_sf_hash_valid x ->
  shrincs_stateful_sim_rom
    (set_heap s0 shrincs_prf_rom_loc
       (setm (get_heap s0 shrincs_prf_rom_loc) x md),
     set_heap s1 shrincs_fxmss_rom_loc
       (setm (get_heap s1 shrincs_fxmss_rom_loc)
         (shrincs_fxmss_rom_internal_query x) md)).
Proof.
rewrite /shrincs_stateful_sim_rom /rel_app /get_side.
cbn [fst snd].
rewrite !get_set_heap_eq.
exact: shrincs_fxmss_rom_rom_rel_set.
Qed.

Definition shrincs_stateful_sim_caches
    (internal : option shrincs_fxmss_state)
    (shared : chMap (kh_M shrincs_khf_prf_msg) (bytes 16))
    (sf : chMap (shrincs_fxmss_coord × shrincs_fxmss_bytes) (bytes 16))
    (sl : chMap (kh_M shrincs_khf_prf_msg) (bytes 16)) : Prop :=
  match internal with
  | None => shared = emptym /\ sf = emptym /\ sl = emptym
  | Some st => shrincs_stateful_randomizers_rel st.1.1.1 shared sf sl
  end.

Definition shrincs_stateful_sim_randomizers : precond :=
  rel_app [:: (rhs, shrincs_fxmss_st_loc); (lhs, shrincs_prf_randomizers_loc);
    (rhs, shrincs_fxmss_rt_loc); (rhs, shrincs_stateful_randomizers_loc)]
    shrincs_stateful_sim_caches.

Lemma shrincs_stateful_sim_randomizers_put (l : Location) (v : l) :
  l.1 \notin [:: shrincs_fxmss_st_loc.1; shrincs_prf_randomizers_loc.1;
    shrincs_fxmss_rt_loc.1; shrincs_stateful_randomizers_loc.1] ->
  put_pre_cond l v shrincs_stateful_sim_randomizers.
Proof.
move=> hl.
apply: put_pre_cond_rel_app.
exact: hl.
Qed.

Lemma shrincs_stateful_sim_randomizers_sf s0 s1 st a m r :
  get_heap s1 shrincs_fxmss_st_loc = Some st ->
  shrincs_stateful_sim_randomizers (s0,s1) ->
  shrincs_stateful_sim_randomizers
    (set_heap s0 shrincs_prf_randomizers_loc
       (setm (get_heap s0 shrincs_prf_randomizers_loc)
         (shrincs_fxmss_prf_msg_input st.1.1.1 a m) r),
     set_heap s1 shrincs_fxmss_rt_loc
       (setm (get_heap s1 shrincs_fxmss_rt_loc) (a,m) r)).
Proof.
move=> hst.
rewrite /shrincs_stateful_sim_randomizers /rel_app /get_side.
cbn [fst snd].
rewrite !get_set_heap_eq !get_set_heap_neq // hst.
exact: shrincs_stateful_randomizers_set_sf.
Qed.

Lemma shrincs_stateful_sim_randomizers_sl s0 s1 st random m r :
  get_heap s1 shrincs_fxmss_st_loc = Some st ->
  shrincs_stateful_sim_randomizers (s0,s1) ->
  shrincs_stateful_sim_randomizers
    (set_heap s0 shrincs_prf_randomizers_loc
       (setm (get_heap s0 shrincs_prf_randomizers_loc)
         (shrincs_slh_prf_msg_input random m) r),
     set_heap s1 shrincs_stateful_randomizers_loc
       (setm (get_heap s1 shrincs_stateful_randomizers_loc)
         (shrincs_slh_prf_msg_input random m) r)).
Proof.
move=> hst.
rewrite /shrincs_stateful_sim_randomizers /rel_app /get_side.
cbn [fst snd].
rewrite !get_set_heap_eq !get_set_heap_neq // hst.
exact: shrincs_stateful_randomizers_set_sl.
Qed.

Definition shrincs_stateful_sim_private : Locations :=
  unionm shrincs_prf_locations
    (unionm shrincs_stateful_locations shrincs_fxmss_locs).

Lemma shrincs_stateful_sim_private_outside (i : nat) :
  i \notin domm shrincs_stateful_sim_private ->
  i \notin domm shrincs_prf_locations /\
  i \notin domm shrincs_stateful_locations /\
  i \notin domm shrincs_fxmss_locs.
Proof.
rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU !negb_or.
by move=> /andP [hp /andP [hr hi]].
Qed.

Lemma shrincs_stateful_sim_keys_external (l : Location) (v : l) :
  l.1 \notin domm shrincs_stateful_sim_private ->
  put_pre_cond l v shrincs_stateful_sim_keys.
Proof.
move=> /shrincs_stateful_sim_private_outside [hp [hr hi]].
apply: shrincs_stateful_sim_keys_put.
move: hp hr hi.
rewrite /shrincs_prf_locations /shrincs_stateful_locations /shrincs_fxmss_locs.
rewrite !domm_set domm0 !in_fset1U in_fset0 !orbF !negb_or.
move=> hp hr hi.
repeat match goal with
| h : is_true (_ && _) |- _ => move/andP: h => [? ?]
end.
repeat match goal with
| |- is_true (_ && _) => apply/andP; split
end.
all: assumption || exact: isT.
Qed.

Lemma shrincs_stateful_sim_logs_external (l : Location) (v : l) :
  l.1 \notin domm shrincs_stateful_sim_private ->
  put_pre_cond l v shrincs_stateful_sim_logs.
Proof.
move=> /shrincs_stateful_sim_private_outside [hp [hr hi]].
apply: shrincs_stateful_sim_logs_put.
move: hp hr hi.
rewrite /shrincs_prf_locations /shrincs_stateful_locations /shrincs_fxmss_locs.
rewrite !domm_set domm0 !in_fset1U in_fset0 !orbF !negb_or.
move=> hp hr hi.
repeat match goal with
| h : is_true (_ && _) |- _ => move/andP: h => [? ?]
end.
repeat match goal with
| |- is_true (_ && _) => apply/andP; split
end.
all: assumption || exact: isT.
Qed.

Lemma shrincs_stateful_sim_sign_count_external (l : Location) (v : l) :
  l.1 \notin domm shrincs_stateful_sim_private ->
  put_pre_cond l v shrincs_stateful_sim_sign_count.
Proof.
move=> /shrincs_stateful_sim_private_outside [hp [hr hi]].
apply: shrincs_stateful_sim_sign_count_put.
move: hp hr hi.
rewrite /shrincs_prf_locations /shrincs_stateful_locations /shrincs_fxmss_locs.
rewrite !domm_set domm0 !in_fset1U in_fset0 !orbF !negb_or.
move=> hp hr hi.
repeat match goal with
| h : is_true (_ && _) |- _ => move/andP: h => [? ?]
end.
repeat match goal with
| |- is_true (_ && _) => apply/andP; split
end.
all: assumption || exact: isT.
Qed.

Lemma shrincs_stateful_sim_hash_count_external (l : Location) (v : l) :
  l.1 \notin domm shrincs_stateful_sim_private ->
  put_pre_cond l v shrincs_stateful_sim_hash_count.
Proof.
move=> /shrincs_stateful_sim_private_outside [hp [hr hi]].
apply: shrincs_stateful_sim_hash_count_put.
move: hp hr hi.
rewrite /shrincs_prf_locations /shrincs_stateful_locations /shrincs_fxmss_locs.
rewrite !domm_set domm0 !in_fset1U in_fset0 !orbF !negb_or.
move=> hp hr hi.
repeat match goal with
| h : is_true (_ && _) |- _ => move/andP: h => [? ?]
end.
repeat match goal with
| |- is_true (_ && _) => apply/andP; split
end.
all: assumption || exact: isT.
Qed.

Lemma shrincs_stateful_sim_flags_external done (l : Location) (v : l) :
  l.1 \notin domm shrincs_stateful_sim_private ->
  put_pre_cond l v (shrincs_stateful_sim_flags done).
Proof.
move=> /shrincs_stateful_sim_private_outside [hp [hr hi]].
apply: shrincs_stateful_sim_flags_put.
move: hp hr hi.
rewrite /shrincs_prf_locations /shrincs_stateful_locations /shrincs_fxmss_locs.
rewrite !domm_set domm0 !in_fset1U in_fset0 !orbF !negb_or.
move=> hp hr hi.
repeat match goal with
| h : is_true (_ && _) |- _ => move/andP: h => [? ?]
end.
repeat match goal with
| |- is_true (_ && _) => apply/andP; split
end.
all: assumption || exact: isT.
Qed.

Lemma shrincs_stateful_sim_rom_external (l : Location) (v : l) :
  l.1 \notin domm shrincs_stateful_sim_private ->
  put_pre_cond l v shrincs_stateful_sim_rom.
Proof.
move=> /shrincs_stateful_sim_private_outside [hp [hr hi]].
apply: shrincs_stateful_sim_rom_put.
move: hp hr hi.
rewrite /shrincs_prf_locations /shrincs_stateful_locations /shrincs_fxmss_locs.
rewrite !domm_set domm0 !in_fset1U in_fset0 !orbF !negb_or.
move=> hp hr hi.
repeat match goal with
| h : is_true (_ && _) |- _ => move/andP: h => [? ?]
end.
repeat match goal with
| |- is_true (_ && _) => apply/andP; split
end.
all: assumption || exact: isT.
Qed.

Lemma shrincs_stateful_sim_randomizers_external (l : Location) (v : l) :
  l.1 \notin domm shrincs_stateful_sim_private ->
  put_pre_cond l v shrincs_stateful_sim_randomizers.
Proof.
move=> /shrincs_stateful_sim_private_outside [hp [hr hi]].
apply: shrincs_stateful_sim_randomizers_put.
move: hp hr hi.
rewrite /shrincs_prf_locations /shrincs_stateful_locations /shrincs_fxmss_locs.
rewrite !domm_set domm0 !in_fset1U in_fset0 !orbF !negb_or.
move=> hp hr hi.
repeat match goal with
| h : is_true (_ && _) |- _ => move/andP: h => [? ?]
end.
repeat match goal with
| |- is_true (_ && _) => apply/andP; split
end.
all: assumption || exact: isT.
Qed.

Definition shrincs_stateful_sim_live : precond :=
  shrincs_stateful_sim_keys ⋊ shrincs_stateful_sim_logs ⋊
  shrincs_stateful_sim_sign_count ⋊ shrincs_stateful_sim_hash_count ⋊
  shrincs_stateful_sim_flags false ⋊ shrincs_stateful_sim_rom ⋊
  shrincs_stateful_sim_randomizers.

Definition shrincs_stateful_sim_done : precond :=
  shrincs_stateful_sim_flags true.

Definition shrincs_stateful_sim_inv : precond :=
  heap_ignore shrincs_stateful_sim_private ⋊
  (fun h => shrincs_stateful_sim_live h \/ shrincs_stateful_sim_done h).

Lemma shrincs_stateful_sim_live_put (l : Location) (v : l) :
  l.1 \notin domm shrincs_stateful_sim_private ->
  put_pre_cond l v shrincs_stateful_sim_live.
Proof.
move=> hl.
unfold shrincs_stateful_sim_live.
apply: put_pre_cond_conj; last exact: shrincs_stateful_sim_randomizers_external hl.
apply: put_pre_cond_conj; last exact: shrincs_stateful_sim_rom_external hl.
apply: put_pre_cond_conj; last exact: shrincs_stateful_sim_flags_external hl.
apply: put_pre_cond_conj; last exact: shrincs_stateful_sim_hash_count_external hl.
apply: put_pre_cond_conj; last exact: shrincs_stateful_sim_sign_count_external hl.
apply: put_pre_cond_conj; last exact: shrincs_stateful_sim_logs_external hl.
exact: shrincs_stateful_sim_keys_external hl.
Qed.

Lemma shrincs_stateful_sim_done_put (l : Location) (v : l) :
  l.1 \notin domm shrincs_stateful_sim_private ->
  put_pre_cond l v shrincs_stateful_sim_done.
Proof. exact: shrincs_stateful_sim_flags_external. Qed.

Lemma shrincs_stateful_sim_inv_put (l : Location) (v : l) :
  l.1 \notin domm shrincs_stateful_sim_private ->
  put_pre_cond l v shrincs_stateful_sim_inv.
Proof.
move=> hl.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
move=> s0 s1 [hi|hi].
- left; exact (@shrincs_stateful_sim_live_put l v hl s0 s1 hi).
- right; exact (@shrincs_stateful_sim_done_put l v hl s0 s1 hi).
Qed.

Lemma shrincs_stateful_sim_initial :
  shrincs_stateful_sim_inv (empty_heap, empty_heap).
Proof.
split.
- by move=> l hl.
- left.
  unfold shrincs_stateful_sim_live, shrincs_stateful_sim_keys,
    shrincs_stateful_sim_logs, shrincs_stateful_sim_sign_count,
    shrincs_stateful_sim_hash_count, shrincs_stateful_sim_flags,
    shrincs_stateful_sim_rom, shrincs_stateful_sim_randomizers,
    inv_conj, rel_app, get_side.
  cbn [fst snd get_heap].
  rewrite !get_empty_heap.
  repeat split; try reflexivity.
  by move=> m; rewrite in_nil.
Qed.

(** Couple one local stateless randomizer lookup. The caller supplies the
    surrounding invariant and its preservation under the synchronized insert. *)
Lemma shrincs_stateful_randomizer_couple input (pre : precond)
    (he : forall s0 s1, pre (s0,s1) ->
      getm (get_heap s0 shrincs_prf_randomizers_loc) input =
      getm (get_heap s1 shrincs_stateful_randomizers_loc) input)
    (hp : forall s0 s1 r, pre (s0,s1) ->
      pre (set_heap s0 shrincs_prf_randomizers_loc
        (setm (get_heap s0 shrincs_prf_randomizers_loc) input r),
        set_heap s1 shrincs_stateful_randomizers_loc
        (setm (get_heap s1 shrincs_stateful_randomizers_loc) input r))) :
  ⊢ ⦃ fun '(s0,s1) => pre (s0,s1) ⦄
    shrincs_prf_randomizer input ≈ shrincs_stateful_randomizer input
  ⦃ fun '(r0,s0) '(r1,s1) => r0 = r1 /\ pre (s0,s1) ⦄.
Proof.
rewrite /shrincs_prf_randomizer /shrincs_stateful_randomizer.
eapply r_get_remember_lhs => table0.
eapply r_get_remember_rhs => table1.
eapply (r_fact (getm table0 input = getm table1 input)).
- move=> s0 s1 [[hi h0] h1].
  have hh := he s0 s1 hi.
  rewrite /rem_inv /get_side /= in h0 h1.
  by rewrite h0 h1 in hh.
- move=> hh.
  rewrite hh.
  case: (getm table1 input) => [r|].
  + apply: r_ret.
    by move=> s0 s1 [[hi h0] h1].
  + eapply r_scheme_bind; first exact: prog_valid.
    move=> r.
    apply: r_put_lhs.
    apply: r_put_rhs.
    apply: r_ret.
    move=> s0 s1 [s1' [[s0' [[[hi h0] h1] ->]] ->]].
    split; first reflexivity.
    have hi' := hp s0' s1' r hi.
    rewrite /rem_inv /get_side /= in h0 h1.
    by rewrite h0 h1 in hi'.
Qed.

Lemma shrincs_stateful_sim_live_randomizers_sl s0 s1 st random m r :
  get_heap s1 shrincs_fxmss_st_loc = Some st ->
  shrincs_stateful_sim_live (s0,s1) ->
  shrincs_stateful_sim_live
    (set_heap s0 shrincs_prf_randomizers_loc
       (setm (get_heap s0 shrincs_prf_randomizers_loc)
         (shrincs_slh_prf_msg_input random m) r),
     set_heap s1 shrincs_stateful_randomizers_loc
       (setm (get_heap s1 shrincs_stateful_randomizers_loc)
         (shrincs_slh_prf_msg_input random m) r)).
Proof.
move=> hst.
rewrite /shrincs_stateful_sim_live /inv_conj.
move=> [hi hc]; split.
- move: hi.
  rewrite /shrincs_stateful_sim_keys /shrincs_stateful_sim_logs
    /shrincs_stateful_sim_sign_count /shrincs_stateful_sim_hash_count
    /shrincs_stateful_sim_flags /shrincs_stateful_sim_rom /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq.
- exact: shrincs_stateful_sim_randomizers_sl hst hc.
Qed.

Lemma shrincs_stateful_sim_live_randomizers_sf s0 s1 st a m r :
  get_heap s1 shrincs_fxmss_st_loc = Some st ->
  shrincs_stateful_sim_live (s0,s1) ->
  shrincs_stateful_sim_live
    (set_heap s0 shrincs_prf_randomizers_loc
       (setm (get_heap s0 shrincs_prf_randomizers_loc)
         (shrincs_fxmss_prf_msg_input st.1.1.1 a m) r),
     set_heap s1 shrincs_fxmss_rt_loc
       (setm (get_heap s1 shrincs_fxmss_rt_loc) (a,m) r)).
Proof.
move=> hst.
rewrite /shrincs_stateful_sim_live /inv_conj.
move=> [hi hc]; split.
- move: hi.
  rewrite /shrincs_stateful_sim_keys /shrincs_stateful_sim_logs
    /shrincs_stateful_sim_sign_count /shrincs_stateful_sim_hash_count
    /shrincs_stateful_sim_flags /shrincs_stateful_sim_rom /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq.
- exact: shrincs_stateful_sim_randomizers_sf hst hc.
Qed.

Lemma shrincs_stateful_randomizer_sl st random m :
  ⊢ ⦃ fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_live (s0,s1) /\
      get_heap s1 shrincs_fxmss_st_loc = Some st ⦄
    shrincs_prf_randomizer (shrincs_slh_prf_msg_input random m) ≈
    shrincs_stateful_randomizer (shrincs_slh_prf_msg_input random m)
  ⦃ fun '(r0,s0) '(r1,s1) => r0 = r1 /\
      (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
       shrincs_stateful_sim_live (s0,s1) /\
       get_heap s1 shrincs_fxmss_st_loc = Some st) ⦄.
Proof.
eapply (shrincs_stateful_randomizer_couple
  (shrincs_slh_prf_msg_input random m)
  (fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_live (s0,s1) /\
    get_heap s1 shrincs_fxmss_st_loc = Some st)).
- move=> s0 s1 [hi [hl hs]].
  have hc := proj2 hl.
  rewrite /shrincs_stateful_sim_randomizers /rel_app /get_side in hc.
  cbn [fst snd] in hc.
  rewrite hs in hc.
  exact: (proj2 hc random m).
- move=> s0 s1 r [hi [hl hs]].
  split.
  + apply: heap_ignore_set_l.
    * by rewrite /shrincs_stateful_sim_private domm_union in_fsetU
        /shrincs_prf_locations !domm_set !in_fset1U eqxx !orbT.
    * apply: heap_ignore_set_r hi.
      by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
        /shrincs_stateful_locations !domm_set !in_fset1U eqxx !orbT.
  + split; first exact: shrincs_stateful_sim_live_randomizers_sl hs hl.
    by rewrite get_set_heap_neq.
Qed.

Lemma shrincs_stateful_sim_state_next table msgkey pk sp n router internal
    keys ks kp next :
  shrincs_stateful_sim_state (Some (table,(msgkey,(pk,(sp,n)))))
    router internal keys ks kp next ->
  shrincs_stateful_sim_state (Some (table,(msgkey,(pk,(sp,n.+1)))))
    router internal keys ks kp next.+1.
Proof.
case: router => [[sl rpk]|]; last by [].
case: internal => [[[[pp partner] root] isp]|]; last by [].
rewrite /shrincs_stateful_sim_state.
move=> [hpk [hsp [hn hr]]].
by rewrite hn.
Qed.

Lemma shrincs_stateful_sim_keys_next s0 s1 table msgkey pk sp n :
  get_heap s0 shrincs_prf_st_loc = Some (table,(msgkey,(pk,(sp,n)))) ->
  shrincs_stateful_sim_keys (s0,s1) ->
  shrincs_stateful_sim_keys
    (set_heap s0 shrincs_prf_st_loc (Some (table,(msgkey,(pk,(sp,n.+1))))),
     set_heap s1 shrincs_fxmss_next_loc
       (get_heap s1 shrincs_fxmss_next_loc).+1).
Proof.
move=> hs.
rewrite /shrincs_stateful_sim_keys /rel_app /get_side.
cbn [fst snd].
rewrite !get_set_heap_eq !get_set_heap_neq // hs.
exact: shrincs_stateful_sim_state_next.
Qed.

Lemma shrincs_stateful_sim_live_hash_charge s0 s1 :
  shrincs_stateful_sim_live (s0,s1) ->
  shrincs_stateful_sim_live
    (set_heap s0 path_rom.ps_hcnt_loc (get_heap s0 path_rom.ps_hcnt_loc).+1,
     set_heap (set_heap s1 shrincs_stateful_hcnt_loc
       (get_heap s1 shrincs_stateful_hcnt_loc).+1) shrincs_fxmss_hcnt_loc
       (get_heap s1 shrincs_fxmss_hcnt_loc).+1).
Proof.
rewrite /shrincs_stateful_sim_live /inv_conj.
move=> [[[[hi hh] hf] hr] hc].
split.
- split.
  + split.
    * split.
      -- move: hi.
         rewrite /shrincs_stateful_sim_keys /shrincs_stateful_sim_logs
           /shrincs_stateful_sim_sign_count /rel_app /get_side.
         cbn [fst snd].
         by rewrite !get_set_heap_neq.
      -- exact: shrincs_stateful_sim_hash_count_charge hh.
    * move: hf.
      rewrite /shrincs_stateful_sim_flags /rel_app /get_side.
      cbn [fst snd].
      by rewrite !get_set_heap_neq.
  + move: hr.
    rewrite /shrincs_stateful_sim_rom /rel_app /get_side.
    cbn [fst snd].
    by rewrite !get_set_heap_neq.
- move: hc.
  rewrite /shrincs_stateful_sim_randomizers /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq.
Qed.

Lemma shrincs_stateful_sim_heap_hash_charge s0 s1 :
  heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_live (s0,s1) ->
  heap_ignore shrincs_stateful_sim_private
    (set_heap s0 path_rom.ps_hcnt_loc (get_heap s0 path_rom.ps_hcnt_loc).+1,
     set_heap (set_heap s1 shrincs_stateful_hcnt_loc
       (get_heap s1 shrincs_stateful_hcnt_loc).+1) shrincs_fxmss_hcnt_loc
       (get_heap s1 shrincs_fxmss_hcnt_loc).+1) /\
  shrincs_stateful_sim_live
    (set_heap s0 path_rom.ps_hcnt_loc (get_heap s0 path_rom.ps_hcnt_loc).+1,
     set_heap (set_heap s1 shrincs_stateful_hcnt_loc
       (get_heap s1 shrincs_stateful_hcnt_loc).+1) shrincs_fxmss_hcnt_loc
       (get_heap s1 shrincs_fxmss_hcnt_loc).+1).
Proof.
move=> [hi hl]; split.
- apply: heap_ignore_set_l.
  + by rewrite /shrincs_stateful_sim_private domm_union in_fsetU
      /shrincs_prf_locations !domm_set !in_fset1U eqxx !orbT.
  + apply: heap_ignore_set_r.
    * by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
        /shrincs_fxmss_locs !domm_set !in_fset1U eqxx !orbT.
    * apply: heap_ignore_set_r hi.
      by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
        /shrincs_stateful_locations !domm_set !in_fset1U eqxx !orbT.
- exact: shrincs_stateful_sim_live_hash_charge hl.
Qed.

Lemma shrincs_stateful_sim_live_rom_set s0 s1 x md :
  shrincs_stateful_sim_live (s0,s1) -> fxmss_sf_hash_valid x ->
  shrincs_stateful_sim_live
    (set_heap s0 shrincs_prf_rom_loc
       (setm (get_heap s0 shrincs_prf_rom_loc) x md),
     set_heap s1 shrincs_fxmss_rom_loc
       (setm (get_heap s1 shrincs_fxmss_rom_loc)
         (shrincs_fxmss_rom_internal_query x) md)).
Proof.
rewrite /shrincs_stateful_sim_live /inv_conj.
move=> [[hi hr] hc] hx.
split.
- split.
  + move: hi.
    rewrite /shrincs_stateful_sim_keys /shrincs_stateful_sim_logs
      /shrincs_stateful_sim_sign_count /shrincs_stateful_sim_hash_count
      /shrincs_stateful_sim_flags /rel_app /get_side.
    cbn [fst snd].
    by rewrite !get_set_heap_neq.
  + exact: shrincs_stateful_sim_rom_set hr hx.
- move: hc.
  rewrite /shrincs_stateful_sim_randomizers /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq.
Qed.

Lemma shrincs_stateful_sim_heap_rom_set s0 s1 x md :
  heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_live (s0,s1) ->
  fxmss_sf_hash_valid x ->
  heap_ignore shrincs_stateful_sim_private
    (set_heap s0 shrincs_prf_rom_loc
       (setm (get_heap s0 shrincs_prf_rom_loc) x md),
     set_heap s1 shrincs_fxmss_rom_loc
       (setm (get_heap s1 shrincs_fxmss_rom_loc)
         (shrincs_fxmss_rom_internal_query x) md)) /\
  shrincs_stateful_sim_live
    (set_heap s0 shrincs_prf_rom_loc
       (setm (get_heap s0 shrincs_prf_rom_loc) x md),
     set_heap s1 shrincs_fxmss_rom_loc
       (setm (get_heap s1 shrincs_fxmss_rom_loc)
         (shrincs_fxmss_rom_internal_query x) md)).
Proof.
move=> [hi hl] hx; split.
- apply: heap_ignore_set_l.
  + by rewrite /shrincs_stateful_sim_private domm_union in_fsetU
      /shrincs_prf_locations !domm_set !in_fset1U eqxx !orbT.
  + apply: heap_ignore_set_r hi.
    by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
      /shrincs_fxmss_locs !domm_set !in_fset1U eqxx !orbT.
- exact: shrincs_stateful_sim_live_rom_set hl hx.
Qed.

Lemma shrincs_stateful_rom_lookup_couple x :
  fxmss_sf_hash_valid x ->
  ⊢ ⦃ fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_live (s0,s1) ⦄
    path_rom.shared_lookup (shrincs_rom_scheme false) x ≈
    shrincs_fxmss_lookup shrincs_fxmss_sha256 (shrincs_fxmss_rom_internal_query x)
  ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\
      (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
       shrincs_stateful_sim_live (s0,s1)) ⦄.
Proof.
move=> hx.
rewrite /path_rom.shared_lookup /shrincs_fxmss_lookup.
eapply r_get_remember_lhs with
  (pre := fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_live (s0,s1)) => mp.
eapply r_get_remember_rhs => mi.
eapply (r_fact (getm mp x = getm mi (shrincs_fxmss_rom_internal_query x))).
- move=> s0 s1 [[hinv hp] hi].
  have hr : shrincs_stateful_sim_rom (s0,s1) := proj2 (proj1 (proj2 hinv)).
  rewrite /shrincs_stateful_sim_rom /rel_app /get_side in hr.
  cbn [fst snd] in hr.
  have hm := hr x hx.
  rewrite /rem_inv /get_side /= in hp hi.
  by rewrite hp hi in hm.
- move=> hm.
  rewrite -hm.
  case: (getm mp x) => [md|].
  + apply: r_ret.
    by move=> s0 s1 [[hinv hp] hi].
  + eapply (r_scheme_bind (dBytes 32)); first exact: prog_valid.
    move=> md.
    apply: r_put_lhs.
    apply: r_put_rhs.
    apply: r_ret.
    move=> s0 s1 [s1' [[s0' [[[hinv hp] hi] ->]] ->]].
    split; first reflexivity.
    rewrite /rem_inv /get_side /= in hp hi.
    rewrite -hp -hi.
    exact: shrincs_stateful_sim_heap_rom_set hinv hx.
Qed.

(** The routed HASH oracle charges all three counters together and uses
    the same lazily sampled digest table on valid inputs. *)
Lemma shrincs_stateful_hash_couple q_s q_h x :
  ⊢ ⦃ fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_live (s0,s1) ⦄
    path_rom.hash_body (shrincs_rom_scheme false) q_h x ≈
    code_link (shrincs_stateful_hash_body q_h x)
      (G_forge_randomized shrincs_fxmss_sha256
        (shrincs_fxmss_resources_of q_s q_h) true)
  ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\
      (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
       shrincs_stateful_sim_live (s0,s1)) ⦄.
Proof.
rewrite /shrincs_stateful_hash_body /path_rom.hash_body.
cbn [code_link].
eapply r_get_remember_lhs with
  (pre := fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_live (s0,s1)) => done.
eapply r_get_remember_rhs => rdone.
eapply (r_fact (done = false /\ rdone = false)).
{ move=> s0 s1 [[[hi hl] hd] hr].
  have hf := proj2 (proj1 (proj1 hl)).
  rewrite /shrincs_stateful_sim_flags /rel_app /get_side in hf.
  cbn [fst snd] in hf.
  rewrite /rem_inv /get_side /= in hd hr.
  rewrite hd hr in hf.
  exact (conj (proj1 hf) (proj1 (proj2 hf))). }
move=> [-> ->].
cbn [negb assertD code_link].
eapply r_get_remember_lhs => count.
eapply (r_get_rhs_known shrincs_stateful_hcnt_loc count).
{ move=> s0 s1 [[[[hi hl] hd] hr] hc].
  have hh := proj2 (proj1 (proj1 (proj1 hl))).
  rewrite /shrincs_stateful_sim_hash_count /rel_app /get_side in hh.
  cbn [fst snd] in hh.
  rewrite /rem_inv /get_side /= in hc.
  by rewrite -(proj1 hh) hc. }
case hb: (count < q_h).
- cbn [assertD code_link].
  apply: r_put_lhs.
  apply: r_put_rhs.
  fold @code_link.
  rewrite bind_ret.
  have hresolve :
    resolve (G_forge_randomized shrincs_fxmss_sha256
      (shrincs_fxmss_resources_of q_s q_h) true)
      (mkopsig shrincs_fxmss_op_hash shrincs_fxmss_hmsg_input ('option (bytes 32)))
      (shrincs_fxmss_rom_route_query x) =
    (idone ← get shrincs_fxmss_done_loc ;;
     #assert ~~ idone ;;
     hc ← get shrincs_fxmss_hcnt_loc ;;
     #assert hc < q_h ;;
     #put shrincs_fxmss_hcnt_loc := hc.+1 ;;
     if BinInt.Z.leb (BinInt.Z.of_nat (size (shrincs_fxmss_rom_route_query x).2.2.2))
         (BinInt.Z.sub (BinInt.Z.pow 2 61) 111) then
       md ← shrincs_fxmss_lookup shrincs_fxmss_sha256
         (shrincs_fxmss_rom_route_query x) ;; ret (Some md)
     else ret None).
  { by rewrite /G_forge_randomized /G_forge /resolve /= coerce_kleisliE. }
  rewrite hresolve.
  eapply (r_get_rhs_known shrincs_fxmss_done_loc false).
  { move=> s0 s1 [s1' [[s0' [[[[hinv hd] hr] hc] hs0]] hs1]].
    subst s0 s1.
    rewrite get_set_heap_neq //.
    have hf := proj2 (proj1 (proj1 (proj2 hinv))).
    rewrite /shrincs_stateful_sim_flags /rel_app /get_side in hf.
    cbn [fst snd] in hf.
    exact: (proj2 (proj2 hf)). }
  cbn [negb assertD].
  eapply (r_get_rhs_known shrincs_fxmss_hcnt_loc count).
  { move=> s0 s1 [s1' [[s0' [[[[hinv hd] hr] hc] hs0]] hs1]].
    subst s0 s1.
    rewrite get_set_heap_neq //.
    have hh := proj2 (proj1 (proj1 (proj1 (proj2 hinv)))).
    rewrite /shrincs_stateful_sim_hash_count /rel_app /get_side in hh.
    cbn [fst snd] in hh.
    rewrite /rem_inv /get_side /= in hc.
    by rewrite -(proj2 hh) hc. }
  rewrite hb.
  cbn [assertD].
  apply: r_put_rhs.
  eapply rpre_weaken_rule with
    (pre := fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_live (s0,s1)).
  2: {
    move=> s0 s1 [s1' [[s1'' [[s0' [[[[hinv hd] hr] hc] ->]] ->]] ->]].
    have hh := proj2 (proj1 (proj1 (proj1 (proj2 hinv)))).
    rewrite /shrincs_stateful_sim_hash_count /rel_app /get_side in hh.
    cbn [fst snd] in hh.
    rewrite /rem_inv /get_side /= in hc.
    have hnew := shrincs_stateful_sim_heap_hash_charge s0' s1'' hinv.
    rewrite -(proj1 hh) -(proj2 hh) hc in hnew.
    exact hnew.
  }
  rewrite shrincs_fxmss_rom_route_query_domain.
  case hx: (fxmss_sf_hash_valid x).
  + rewrite (shrincs_fxmss_rom_route_query_valid x hx).
    change (path_rom.ps_hash_valid (shrincs_rom_scheme false) x)
      with (fxmss_sf_hash_valid x).
    rewrite hx.
    eapply r_bind with
      (mid := fun '(v0,s0) '(v1,s1) => v0 = v1 /\
        (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
         shrincs_stateful_sim_live (s0,s1))).
    * exact: shrincs_stateful_rom_lookup_couple hx.
    * move=> md0 md1.
      apply: r_ret.
      by move=> s0 s1 [-> hi].
  + change (path_rom.ps_hash_valid (shrincs_rom_scheme false) x)
      with (fxmss_sf_hash_valid x).
    rewrite hx.
    apply: r_ret.
    by move=> s0 s1 hi.
- cbn [assertD code_link].
  exact: r_fail.
Qed.

Lemma shrincs_stateful_uniform_keys_reindex pp sp :
  shrincs_prf_uniform_keys pp sp =
    (keys ← shrincs_fxmss_sample_keys shrincs_fxmss_sha256
       (shrincs_fxmss_schedule sp) ;;
     sl ← shrincs_stateful_uniform_keys pp ;;
     ret (unionm (shrincs_stateful_flat_keys pp sp.1 (uint U8 sp.2)
       (shrincs_fxmss_schedule sp) keys) sl)).
Proof.
rewrite shrincs_stateful_uniform_keys_split.
rewrite (shrincs_stateful_sample_flat pp sp.1 (uint U8 sp.2)
  (shrincs_fxmss_schedule sp) (shrincs_fxmss_prf_schedule_uniq sp)).
rewrite /shrincs_stateful_uniform_keys.
set draw := shrincs_fxmss_sample_keys shrincs_fxmss_sha256
  (shrincs_fxmss_schedule sp).
set sl_draw := shrincs_prf_sample_table (shrincs_stateful_stateless_schedule pp).
clearbody draw sl_draw.
rewrite bind_assoc.
apply: bind_cong; first reflexivity.
apply: functional_extensionality => keys.
reflexivity.
Qed.

Lemma shrincs_stateful_sim_logs_gen s0 s1 st :
  get_heap s1 shrincs_stateful_st_loc = None ->
  shrincs_stateful_sim_logs (s0,s1) ->
  shrincs_stateful_sim_logs
    (s0, set_heap s1 shrincs_stateful_st_loc (Some st)).
Proof.
move=> hst.
rewrite /shrincs_stateful_sim_logs /rel_app /get_side.
cbn [fst snd].
rewrite get_set_heap_eq !get_set_heap_neq //.
move=> [he [hs hc]].
have hn := hc hst.
rewrite hn in he hs *.
split; first exact he.
split; first exact hs.
by discriminate.
Qed.

Lemma shrincs_stateful_sim_state_flags full router internal keys ks kp next :
  shrincs_stateful_sim_state full router internal keys ks kp next ->
  isSome full = isSome router /\ isSome router = isSome internal.
Proof.
case: full => [[table [msgkey [pk [sp n]]]]|];
  case: router => [[sl rpk]|];
  case: internal => [[[[pp partner] root] isp]|] //.
Qed.

Lemma shrincs_stateful_sim_state_gen (pp sl_root sf_root : bytes 16) sp keys sl msgkey ks kp :
  shrincs_fxmss_structure_legal sp.1 sp.2 ->
  known_message_keys_total (shrincs_fxmss_schedule sp) keys ->
  shrincs_stateful_sim_state
    (Some (unionm (shrincs_stateful_flat_keys pp sp.1 (uint U8 sp.2)
      (shrincs_fxmss_schedule sp) keys) sl,
      (msgkey, ([tuple of pp ++ sl_root ++ sf_root], (sp,0)))))
    (Some (sl, [tuple of pp ++ sl_root ++ sf_root]))
    (Some ((pp, zeros 16, sf_root), sp)) keys (Some ks) (Some kp) 0.
Proof.
move=> hl hk.
rewrite /shrincs_stateful_sim_state.
repeat split; try reflexivity; try assumption.
- change (slice (pp ++ sl_root ++ sf_root) 0 16 = pp).
  by rewrite slice_cat_head.
- change (slice (pp ++ sl_root ++ sf_root) (16 + (16 + 0)) 16 = sf_root).
  by rewrite !slice_cat_tail slice_all.
Qed.

Lemma shrincs_stateful_sample_bytes_rhs (B : choiceType) n
    (pre : precond) (post : postcond B B) (c : raw_code B)
    (k : bytes n -> raw_code B) :
  (forall x, ⊢ ⦃ pre ⦄ c ≈ k x ⦃ post ⦄) ->
  ⊢ ⦃ pre ⦄ c ≈ (x ← dBytes n ;; k x) ⦃ post ⦄.
Proof.
elim: n k => [|n ih] k hk.
- exact: (hk (nil_tuple _)).
- change (⊢ ⦃ pre ⦄ c ≈
    (x ← (b ← dByte ;; xs ← dBytes n ;; ret (cons_tuple b xs)) ;; k x)
    ⦃ post ⦄).
  rewrite !bind_assoc.
  cbn [dByte prog bind].
  eapply r_const_sample_R.
  + apply: LosslessOp_uniform.
  + move=> x.
    rewrite bind_assoc.
    apply: ih => xs.
    exact: hk.
Qed.

Definition shrincs_stateful_sim_gen_heap (h : heap)
    (pp sl_root sf_root : bytes 16) sp ks kp keys sl : heap :=
  set_heap
    (set_heap
      (set_heap
        (set_heap
          (set_heap
            (set_heap h shrincs_fxmss_st_loc
              (Some ((pp, zeros 16, sf_root), sp)))
            shrincs_fxmss_ks_loc (Some ks))
          shrincs_fxmss_kp_loc (Some kp))
        shrincs_fxmss_keys_loc keys)
      shrincs_fxmss_sd_loc emptym)
    shrincs_stateful_st_loc (Some (sl, [tuple of pp ++ sl_root ++ sf_root])).

Lemma shrincs_stateful_sim_keys_gen s0 s1
    (pp sl_root sf_root : bytes 16) sp keys sl msgkey ks kp :
  shrincs_fxmss_structure_legal sp.1 sp.2 ->
  known_message_keys_total (shrincs_fxmss_schedule sp) keys ->
  get_heap s1 shrincs_fxmss_next_loc = 0 ->
  shrincs_stateful_sim_keys
    (set_heap s0 shrincs_prf_st_loc
      (Some (unionm (shrincs_stateful_flat_keys pp sp.1 (uint U8 sp.2)
        (shrincs_fxmss_schedule sp) keys) sl,
        (msgkey, ([tuple of pp ++ sl_root ++ sf_root], (sp,0))))),
     shrincs_stateful_sim_gen_heap s1 pp sl_root sf_root sp ks kp keys sl).
Proof.
move=> hl hk hn.
rewrite /shrincs_stateful_sim_keys /shrincs_stateful_sim_gen_heap
  /rel_app /get_side.
cbn [fst snd].
repeat match goal with
| |- context[get_heap (set_heap ?h ?l ?v) ?l'] =>
  first [rewrite (get_set_heap_eq h l v) |
    rewrite (get_set_heap_neq h l v l' ltac:(reflexivity))]
end.
rewrite hn.
exact: shrincs_stateful_sim_state_gen hl hk.
Qed.

Lemma shrincs_stateful_sim_gen_heap_ignore s0 s1
    (pp sl_root sf_root : bytes 16) sp keys sl msgkey ks kp :
  heap_ignore shrincs_stateful_sim_private (s0,s1) ->
  heap_ignore shrincs_stateful_sim_private
    (set_heap s0 shrincs_prf_st_loc
      (Some (unionm (shrincs_stateful_flat_keys pp sp.1 (uint U8 sp.2)
        (shrincs_fxmss_schedule sp) keys) sl,
        (msgkey, ([tuple of pp ++ sl_root ++ sf_root], (sp,0))))),
     shrincs_stateful_sim_gen_heap s1 pp sl_root sf_root sp ks kp keys sl).
Proof.
move=> hi.
apply: heap_ignore_set_l.
- by rewrite /shrincs_stateful_sim_private domm_union in_fsetU
    /shrincs_prf_locations !domm_set !in_fset1U eqxx ?orbT.
- rewrite /shrincs_stateful_sim_gen_heap.
  do 6 (apply: heap_ignore_set_r; first
    by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
      /shrincs_stateful_locations /shrincs_fxmss_locs
      !domm_set !in_fset1U eqxx ?orbT).
  exact hi.
Qed.

Lemma shrincs_stateful_sim_keys_empty s0 s1 :
  get_heap s0 shrincs_prf_st_loc = None ->
  shrincs_stateful_sim_keys (s0,s1) ->
  get_heap s1 shrincs_stateful_st_loc = None /\
  get_heap s1 shrincs_fxmss_st_loc = None /\
  get_heap s1 shrincs_fxmss_next_loc = 0.
Proof.
move=> hs.
rewrite /shrincs_stateful_sim_keys /rel_app /get_side.
cbn [fst snd].
rewrite hs.
case: (get_heap s1 shrincs_stateful_st_loc) => [[sl pk]|];
  case: (get_heap s1 shrincs_fxmss_st_loc) => [[[[pp partner] root] sp]|] //.
Qed.

Lemma shrincs_stateful_sim_live_gen s0 s1
    (pp sl_root sf_root : bytes 16) sp keys sl msgkey ks kp :
  get_heap s0 shrincs_prf_st_loc = None ->
  shrincs_fxmss_structure_legal sp.1 sp.2 ->
  known_message_keys_total (shrincs_fxmss_schedule sp) keys ->
  shrincs_stateful_sim_live (s0,s1) ->
  shrincs_stateful_sim_live
    (set_heap s0 shrincs_prf_st_loc
      (Some (unionm (shrincs_stateful_flat_keys pp sp.1 (uint U8 sp.2)
        (shrincs_fxmss_schedule sp) keys) sl,
        (msgkey, ([tuple of pp ++ sl_root ++ sf_root], (sp,0))))),
     shrincs_stateful_sim_gen_heap s1 pp sl_root sf_root sp ks kp keys sl).
Proof.
move=> hst hlegal htotal.
rewrite /shrincs_stateful_sim_live /inv_conj.
move=> [[[[[[hkeys hlogs] hsc] hhc] hf] hrom] hc].
have [hrst [hist hn]] := shrincs_stateful_sim_keys_empty s0 s1 hst hkeys.
split; last first.
{ move: hc.
  rewrite /shrincs_stateful_sim_randomizers /shrincs_stateful_sim_gen_heap
    /rel_app /get_side.
  cbn [fst snd].
  repeat match goal with
| |- context[get_heap (set_heap ?h ?l ?v) ?l'] =>
  first [rewrite (get_set_heap_eq h l v) |
    rewrite (get_set_heap_neq h l v l' ltac:(reflexivity))]
end.
  rewrite hist /shrincs_stateful_sim_caches.
  cbn [fst snd].
  move=> [hshared [hsf hsl]].
  rewrite hshared hsf hsl.
  exact: shrincs_stateful_randomizers_empty. }
split; last first.
{ move: hrom.
  rewrite /shrincs_stateful_sim_rom /shrincs_stateful_sim_gen_heap
    /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq. }
split; last first.
{ move: hf.
  rewrite /shrincs_stateful_sim_flags /shrincs_stateful_sim_gen_heap
    /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq. }
split; last first.
{ move: hhc.
  rewrite /shrincs_stateful_sim_hash_count /shrincs_stateful_sim_gen_heap
    /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq. }
split; last first.
{ move: hsc.
  rewrite /shrincs_stateful_sim_sign_count /shrincs_stateful_sim_gen_heap
    /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq. }
split; first exact: shrincs_stateful_sim_keys_gen hlegal htotal hn.
move: hlogs.
rewrite /shrincs_stateful_sim_logs /shrincs_stateful_sim_gen_heap
  /rel_app /get_side.
cbn [fst snd].
repeat match goal with
| |- context[get_heap (set_heap ?h ?l ?v) ?l'] =>
  first [rewrite (get_set_heap_eq h l v) |
    rewrite (get_set_heap_neq h l v l' ltac:(reflexivity))]
end.
move=> [he [hs hcold]].
have hnil := hcold hrst.
rewrite hnil in he hs *.
split; first exact he.
split; first exact hs.
by discriminate.
Qed.

Lemma shrincs_stateful_sim_heap_gen s0 s1
    (pp sl_root sf_root : bytes 16) sp keys sl msgkey ks kp :
  get_heap s0 shrincs_prf_st_loc = None ->
  shrincs_fxmss_structure_legal sp.1 sp.2 ->
  known_message_keys_total (shrincs_fxmss_schedule sp) keys ->
  heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_live (s0,s1) ->
  heap_ignore shrincs_stateful_sim_private
    (set_heap s0 shrincs_prf_st_loc
      (Some (unionm (shrincs_stateful_flat_keys pp sp.1 (uint U8 sp.2)
        (shrincs_fxmss_schedule sp) keys) sl,
        (msgkey, ([tuple of pp ++ sl_root ++ sf_root], (sp,0))))),
     shrincs_stateful_sim_gen_heap s1 pp sl_root sf_root sp ks kp keys sl) /\
  shrincs_stateful_sim_live
    (set_heap s0 shrincs_prf_st_loc
      (Some (unionm (shrincs_stateful_flat_keys pp sp.1 (uint U8 sp.2)
        (shrincs_fxmss_schedule sp) keys) sl,
        (msgkey, ([tuple of pp ++ sl_root ++ sf_root], (sp,0))))),
     shrincs_stateful_sim_gen_heap s1 pp sl_root sf_root sp ks kp keys sl).
Proof.
move=> hs hl hk [hi hv]; split.
- exact: shrincs_stateful_sim_gen_heap_ignore hi.
- exact: shrincs_stateful_sim_live_gen hs hl hk hv.
Qed.

Lemma shrincs_stateful_gen_couple q_s q_h sp :
  ⊢ ⦃ fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_live (s0,s1) ⦄
    shrincs_prf_gen_body shrincs_prf_uniform_keys (ret (zeros 16)) sp ≈
    code_link (shrincs_stateful_gen_body sp)
      (G_forge_randomized shrincs_fxmss_sha256
        (shrincs_fxmss_resources_of q_s q_h) true)
  ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\
      (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
       shrincs_stateful_sim_live (s0,s1)) ⦄.
Proof.
rewrite /shrincs_prf_gen_body /shrincs_stateful_gen_body.
case hv: (shrincs_setup_valid sp).
2: { cbn [assertD code_link].
exact: r_fail.
} cbn [assertD code_link].
eapply r_get_remember_lhs with
  (pre := fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_live (s0,s1)) => full.
eapply r_get_remember_rhs => routed.
eapply (r_fact (isSome full = isSome routed)).
{ move=> s0 s1 [[[hi hl] hf] hr].
have hk := proj1 (proj1 (proj1 (proj1 (proj1 (proj1 hl))))).
rewrite /shrincs_stateful_sim_keys /rel_app /get_side in hk.
cbn [fst snd] in hk.
rewrite /rem_inv /get_side /= in hf hr.
rewrite hf hr in hk.
exact: (proj1 (shrincs_stateful_sim_state_flags _ _ _ _ _ _ _ hk)).
} move=> hsome.
case: full hsome => [full|]; case: routed => [routed|] => hsome.
- cbn [isSome negb assertD code_link].
exact: r_fail.
- discriminate.
- discriminate.
- cbn [isSome negb assertD code_link].
eapply r_get_remember_lhs => done.
eapply r_get_remember_rhs => rdone.
eapply (r_fact (done = false /\ rdone = false)).
{ move=> s0 s1 [[[[[hi hl] hf] hr] hd] hrd].
have hflags := proj2 (proj1 (proj1 hl)).
rewrite /shrincs_stateful_sim_flags /rel_app /get_side in hflags.
cbn [fst snd] in hflags.
rewrite /rem_inv /get_side /= in hd hrd.
rewrite hd hrd in hflags.
exact (conj (proj1 hflags) (proj1 (proj2 hflags))).
} move=> [-> ->].
cbn [negb assertD code_link].
fold @code_link.
cbn [code_link].
rewrite code_link_bind.
cbn [code_link].
rewrite bind_assoc.
cbn beta.
lazymatch goal with
| |- ⊢ ⦃ _ ⦄ _ ≈ bind _ ?k ⦃ _ ⦄ =>
  remember k as slcont eqn:hslcont
end.
have hgen :
  resolve (G_forge_randomized shrincs_fxmss_sha256
    (shrincs_fxmss_resources_of q_s q_h) true)
    (mkopsig shrincs_fxmss_op_gen shrincs_fxmss_setup (bytes 48))
    (sp, zeros 16) =
  (sto ← get shrincs_fxmss_st_loc ;;
   #assert ~~ isSome sto ;;
   idone ← get shrincs_fxmss_done_loc ;;
   #assert ~~ idone ;;
   #assert shrincs_fxmss_structure_legal sp.1 sp.2 ;;
   pp ← dBytes 16 ;;
   ks ← dBytes 16 ;;
   kp ← dBytes 16 ;;
   keys ← shrincs_fxmss_sample_keys shrincs_fxmss_sha256 (shrincs_fxmss_schedule sp) ;;
   let ro := shrincs_fxmss_node shrincs_fxmss_sha256
     (fun a => odflt [::] (getm keys a)) (uint U64 0) (uint U8 255)
     pp sp.1 (uint U8 sp.2) in
   #assert isSome ro ;;
   let root := odflt (zeros 16) ro in
   #put shrincs_fxmss_st_loc := Some ((pp, zeros 16, root), sp) ;;
   #put shrincs_fxmss_ks_loc := Some ks ;;
   #put shrincs_fxmss_kp_loc := Some kp ;;
   #put shrincs_fxmss_keys_loc := keys ;;
   #put shrincs_fxmss_sd_loc := emptym ;;
   ret [tuple of pp ++ zeros 16 ++ root]).
{ by rewrite /G_forge_randomized /G_forge /resolve /= coerce_kleisliE.
} rewrite hgen.
eapply (r_get_bind_rhs shrincs_fxmss_st_loc None).
{ move=> s0 s1 [[[[[hi hl] hf] hr] hd] hrd].
have hk := proj1 (proj1 (proj1 (proj1 (proj1 (proj1 hl))))).
have hs : get_heap s0 shrincs_prf_st_loc = None := hf.
exact: (proj1 (proj2 (shrincs_stateful_sim_keys_empty s0 s1 hs hk))).
} cbn [isSome negb assertD].
eapply (r_get_bind_rhs shrincs_fxmss_done_loc false).
{ move=> s0 s1 [[[[[hi hl] hf] hr] hd] hrd].
have hflags := proj2 (proj1 (proj1 hl)).
rewrite /shrincs_stateful_sim_flags /rel_app /get_side in hflags.
cbn [fst snd] in hflags.
exact: (proj2 (proj2 hflags)).
} cbn [negb assertD].
have hlegal : shrincs_fxmss_structure_legal sp.1 sp.2.
{ exact hv.
} rewrite hlegal.
cbn [assertD].
rewrite bind_assoc.
eapply (r_scheme_bind (dBytes 16)); first exact: prog_valid.
move=> pp.
rewrite bind_assoc.
eapply shrincs_stateful_sample_bytes_rhs.
move=> ks.
rewrite bind_assoc.
eapply shrincs_stateful_sample_bytes_rhs.
move=> kp.
rewrite shrincs_stateful_uniform_keys_reindex bind_assoc.
rewrite bind_assoc.
eapply shrincs_stateful_sample_keys_couple => keys hkeys.
remember (shrincs_stateful_uniform_keys pp) as sl_draw eqn:hdraw.
have vdraw : ValidCode emptym [interface] sl_draw.
{ rewrite hdraw.
exact: shrincs_stateful_uniform_keys_valid.
} rewrite bind_assoc.
cbn [bind].
destruct sp as [b d].
cbn [fst snd].
have hpk sl := shrincs_stateful_public_key_union pp b d keys sl hlegal hkeys.
setoid_rewrite hpk.
case hroot: (shrincs_fxmss_node shrincs_fxmss_sha256
  (fun a => odflt [::] (getm keys a)) (uint U64 0) (uint U8 255)
  pp b (uint U8 d)) => [sf_root|].
- cbn [omap isSome assertD odflt bind].
do 5 apply: r_put_rhs.
rewrite hslcont.
cbn [bind].
cbn [omap odflt oapp].
have hpp : slice [tuple of pp ++ zeros 16 ++ sf_root] 0 16 = pp.
{ change (slice (pp ++ zeros 16 ++ sf_root) 0 16 = pp).
exact: slice_cat_head.
} have hsf : slice [tuple of pp ++ zeros 16 ++ sf_root] 32 16 = sf_root.
{ change (slice (pp ++ zeros 16 ++ sf_root) (16 + (16 + 0)) 16 = sf_root).
by rewrite !slice_cat_tail slice_all.
} rewrite hpp hsf -hdraw code_link_bind.
rewrite (code_link_scheme _ _ _ _ vdraw).
cbn [code_link].
eapply (r_scheme_bind sl_draw); first exact vdraw.
move=> sl.
cbn [code_link].
apply: r_put_lhs.
apply: r_put_rhs.
apply: r_ret.
move=> s0 s1
  [s1a [[s0a [[s1b [[s1c [[s1d [[s1e [[s1f [hpre he1]] he2]] he3]] he4]] he5]] he0]] he6]].
subst s0 s1 s1a s1b s1c s1d s1e.
case: hpre => [[[[hinv hf] hr] hd] hrd].
split; first reflexivity.
exact (@shrincs_stateful_sim_heap_gen s0a s1f pp
  (shrincs_slh_xmss_node shrincs_slh_table pp (shrincs_prf_stateless_keys pp sl)
    (4,0,0) slh_xmss_height 0)
  sf_root (b,d) keys sl (zeros 16) ks kp hf hlegal hkeys hinv).
- cbn [omap oapp isSome assertD bind].
eapply r_transR.
+ exact: r_fail_bind_rhs.
+ eapply rsymmetry.
exact: r_fail_scheme_rhs vdraw.
Qed.

Definition shrincs_stateful_sim_sign_charge_l (h : heap) cm : heap :=
  set_heap
    (set_heap h path_rom.ps_scnt_loc (get_heap h path_rom.ps_scnt_loc).+1)
    shrincs_prf_log_loc (cm :: get_heap h shrincs_prf_log_loc).

Definition shrincs_stateful_sim_sign_charge_r (h : heap) cm : heap :=
  set_heap
    (set_heap h shrincs_stateful_scnt_loc
      (get_heap h shrincs_stateful_scnt_loc).+1)
    shrincs_stateful_log_loc (cm :: get_heap h shrincs_stateful_log_loc).

Lemma shrincs_stateful_sim_live_sign_charge s0 s1 cm :
  isSome (get_heap s1 shrincs_stateful_st_loc) ->
  shrincs_stateful_sim_live (s0,s1) ->
  shrincs_stateful_sim_live
    (shrincs_stateful_sim_sign_charge_l s0 cm,
     shrincs_stateful_sim_sign_charge_r s1 cm).
Proof.
move=> hst.
rewrite /shrincs_stateful_sim_live /inv_conj.
move=> [[[[[[hk hl] hs] hh] hf] hr] hc].
split; last first.
{ move: hc.
  rewrite /shrincs_stateful_sim_randomizers /shrincs_stateful_sim_sign_charge_l
    /shrincs_stateful_sim_sign_charge_r /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq. }
split; last first.
{ move: hr.
  rewrite /shrincs_stateful_sim_rom /shrincs_stateful_sim_sign_charge_l
    /shrincs_stateful_sim_sign_charge_r /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq. }
split; last first.
{ move: hf.
  rewrite /shrincs_stateful_sim_flags /shrincs_stateful_sim_sign_charge_l
    /shrincs_stateful_sim_sign_charge_r /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq. }
split; last first.
{ move: hh.
  rewrite /shrincs_stateful_sim_hash_count /shrincs_stateful_sim_sign_charge_l
    /shrincs_stateful_sim_sign_charge_r /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq. }
split; last first.
{ have hs' := shrincs_stateful_sim_sign_count_local s0 s1 hs.
  move: hs'.
  rewrite /shrincs_stateful_sim_sign_count /shrincs_stateful_sim_sign_charge_l
    /shrincs_stateful_sim_sign_charge_r /rel_app /get_side.
  cbn [fst snd].
  repeat match goal with
| |- context[get_heap (set_heap ?h ?l ?v) ?l'] =>
  first [rewrite (get_set_heap_eq h l v) |
    rewrite (get_set_heap_neq h l v l' ltac:(reflexivity))]
end.
  by []. }
split.
- move: hk.
  rewrite /shrincs_stateful_sim_keys /shrincs_stateful_sim_sign_charge_l
    /shrincs_stateful_sim_sign_charge_r /rel_app /get_side.
  cbn [fst snd].
  by rewrite !get_set_heap_neq.
- have hl' := shrincs_stateful_sim_logs_local s0 s1 cm hst hl.
  move: hl'.
  rewrite /shrincs_stateful_sim_logs /shrincs_stateful_sim_sign_charge_l
    /shrincs_stateful_sim_sign_charge_r /rel_app /get_side.
  cbn [fst snd].
  repeat match goal with
| |- context[get_heap (set_heap ?h ?l ?v) ?l'] =>
  first [rewrite (get_set_heap_eq h l v) |
    rewrite (get_set_heap_neq h l v l' ltac:(reflexivity))]
end.
  by [].
Qed.

Lemma shrincs_stateful_sim_heap_sign_charge s0 s1 cm :
  isSome (get_heap s1 shrincs_stateful_st_loc) ->
  heap_ignore shrincs_stateful_sim_private (s0,s1) /\
    shrincs_stateful_sim_live (s0,s1) ->
  heap_ignore shrincs_stateful_sim_private
    (shrincs_stateful_sim_sign_charge_l s0 cm,
     shrincs_stateful_sim_sign_charge_r s1 cm) /\
  shrincs_stateful_sim_live
    (shrincs_stateful_sim_sign_charge_l s0 cm,
     shrincs_stateful_sim_sign_charge_r s1 cm).
Proof.
move=> hst [hi hv]; split; last exact: shrincs_stateful_sim_live_sign_charge hst hv.
rewrite /shrincs_stateful_sim_sign_charge_l /shrincs_stateful_sim_sign_charge_r.
do 2 (apply: heap_ignore_set_l; first
  by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
    /shrincs_prf_locations !domm_set !in_fset1U eqxx ?orbT).
do 2 (apply: heap_ignore_set_r; first
  by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
    /shrincs_stateful_locations /shrincs_fxmss_locs
    !domm_set !in_fset1U eqxx ?orbT).
exact hi.
Qed.
