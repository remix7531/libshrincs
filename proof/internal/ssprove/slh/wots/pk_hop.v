(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.wots.pk_hop

    The type-1 compression hop: the class is the WOTS-TW public-key compression
    class, the universe commits one target per key of the virtual hypertree and
    the witness of an accepted forgery is a collision of two chain-end lists
    under the same compression. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  model.merkle model.xmss bridge.table games wots.classes wots.schedule
  wots.universe wots.chain_hop hypertree.layer hypertree.forgery.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  th_form filter hop.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From mathcomp Require Import word_ssrZ word.

#[local] Open Scope nat_scope.

Local Opaque leaves_trace leaves_prog slh_wots_keys.

Definition pk_call pp (a : shrincs_slh_coord) keys : tcr_call :=
  hcall_trace (shrincs_slh_wots_pk_address a) (ends_val pp a keys).

Definition pk_targets pp keys : seq tcr_call :=
  class_calls slh_wots_pk_class (leaves_trace pp keys).

Lemma chain_trace_not_pk pp a i s n x :
  all (fun c => ~~ slh_wots_pk_class c.1) (chain_trace pp a i s n x).
Proof. by apply/allP => c /mapP [j _ ->]. Qed.

Lemma ends_trace_not_pk pp a keys :
  all (fun c => ~~ slh_wots_pk_class c.1) (ends_trace pp a keys).
Proof.
rewrite /ends_trace.
apply/allP => c /flatten_mapP [i hi hc].
exact: (allP (chain_trace_not_pk pp a i 0 slh_chain_base.-1 (wots_secret keys a i)) c hc).
Qed.

Lemma leaf_trace_pk_class pp a keys :
  class_calls slh_wots_pk_class (leaf_trace pp a keys) = [:: pk_call pp a keys].
Proof.
rewrite /leaf_trace /class_calls filter_cat.
have hall := ends_trace_not_pk pp a keys.
have -> : [seq c <- ends_trace pp a keys | slh_wots_pk_class c.1] =
    [seq c <- ends_trace pp a keys | pred0 c].
{ apply: eq_in_filter => c hc.
  exact: negbTE (allP hall c hc). }
by rewrite filter_pred0.
Qed.

Lemma pk_targets_eq pp keys :
  pk_targets pp keys = [seq pk_call pp a keys | a <- slh_wots_keys].
Proof.
rewrite /pk_targets class_calls_flatten -map_comp.
rewrite -(flatten_map1 (fun a => pk_call pp a keys) slh_wots_keys).
apply: flatten_map_ext => a.
exact: leaf_trace_pk_class.
Qed.

Lemma slh_wots_pk_tweak_inj a a' :
  slh_coord_wf a -> slh_coord_wf a' ->
  slh_wots_pk_tweak a = slh_wots_pk_tweak a' -> a = a'.
Proof.
case: a => [[l t] k]; case: a' => [[l' t'] k'].
move=> [/= hl [ht hk]] [/= hl' [ht' hk']] h.
have e1 := congr1 (fun x : tweak => x.1.1.1.1.1) h.
have e2 := congr1 (fun x : tweak => x.1.1.1.1.2) h.
have e3 := congr1 (fun x : tweak => x.1.1.2) h.
have := slh_uint_inj U8 _ _ hl hl' e1.
have := slh_uint_inj U64 _ _ ht ht' e2.
have := slh_uint_inj U32 _ _ hk hk' e3.
by move=> -> -> ->.
Qed.

Lemma pk_targets_uniq pp keys : uniq (unzip1 (pk_targets pp keys)).
Proof.
rewrite pk_targets_eq /unzip1 -map_comp.
have hmap : [seq (fst \o (fun a => pk_call pp a keys)) a | a <- slh_wots_keys] =
    [seq slh_wots_pk_tweak a | a <- slh_wots_keys] by [].
rewrite hmap map_inj_in_uniq; last exact: slh_wots_keys_uniq.
move=> a a' ha ha' he.
exact: slh_wots_pk_tweak_inj (slh_wots_keys_wf a ha) (slh_wots_keys_wf a' ha') he.
Qed.

Lemma pk_targets_size pp keys : size (pk_targets pp keys) = slh_wots_count.
Proof. by rewrite pk_targets_eq size_map slh_wots_keys_size. Qed.

Lemma ends_val_eq (pp : bytes 16) (a : shrincs_slh_coord) keys :
  tval (@shrincs_slh_wots_ends shrincs_slh_table pp a
    (shrincs_slh_wots_secrets shrincs_slh_table pp keys a)) = ends_val pp a keys.
Proof.
apply: (@eq_from_nth _ (zeros 16)).
- by rewrite size_tuple /ends_val size_map size_iota.
- move=> i hi.
  rewrite size_tuple in hi.
  rewrite /ends_val (nth_map 0) ?size_iota // nth_iota // add0n.
  have := tnth_nth (zeros 16) (@shrincs_slh_wots_ends shrincs_slh_table pp a
    (shrincs_slh_wots_secrets shrincs_slh_table pp keys a)) (Ordinal hi).
  rewrite /= => <-.
  by rewrite /shrincs_slh_wots_ends tnth_mktuple /shrincs_slh_wots_secrets tnth_mktuple.
Qed.

Lemma pk_call_mem (pp : bytes 16) keys l t k :
  slh_coord_ok l t k ->
  hcall_trace (shrincs_slh_wots_pk_address (l, t, k))
    (@shrincs_slh_wots_ends shrincs_slh_table pp (l, t, k)
      (shrincs_slh_wots_secrets shrincs_slh_table pp keys (l, t, k)))
  \in pk_targets pp keys.
Proof.
move/and3P => [hl ht hk].
rewrite pk_targets_eq.
apply/mapP; exists (l, t, k).
- exact: slh_wots_keys_in.
- rewrite /pk_call /hcall_trace.
  by rewrite -ends_val_eq.
Qed.

Lemma slice_size_seq (s : seq UInt8) : tval (slice s 0 (size s)) = s.
Proof.
rewrite /slice /=.
exact: mkseq_nth.
Qed.

Lemma size_flat_tval (x : seq (bytes 16)) :
  size (flatten [seq tval n | n <- x]) = size x * 16.
Proof.
elim: x => [|n x ih] //=.
by rewrite size_cat size_tuple ih mulSn addnC.
Qed.

Lemma flat_tval_inj (x y : seq (bytes 16)) :
  size x = size y ->
  flatten [seq tval n | n <- x] = flatten [seq tval n | n <- y] -> x = y.
Proof.
elim: x y => [|n x ih] [|m y] //= [hsz] hf.
have hs : size (tval n) = size (tval m) by rewrite !size_tuple.
have hh := @eqseq_cat _ (tval n) (tval m) (flatten [seq tval i | i <- x])
  (flatten [seq tval i | i <- y]) hs.
rewrite hf eqxx in hh.
move/esym/andP: hh => [/eqP hnm /eqP hxy].
have e := ih y hsz hxy.
by rewrite (val_inj hnm) e.
Qed.

Lemma pk_message_inj a (x y : seq (bytes 16)) :
  size x = 35 -> size y = 35 ->
  slh_th_message (shrincs_slh_wots_pk_address a) x =
  slh_th_message (shrincs_slh_wots_pk_address a) y -> x = y.
Proof.
move=> hx hy.
case: a => [[l t] k].
set A := flatten [seq tval n | n <- x].
set B := flatten [seq tval n | n <- y].
have hA : size A = WOTS_TW_CHAINS_SIZE by rewrite /A size_flat_tval hx.
have hB : size B = WOTS_TW_CHAINS_SIZE by rewrite /B size_flat_tval hy.
have eA : tval (slice A 0 WOTS_TW_CHAINS_SIZE) = A.
{ by rewrite -hA slice_size_seq. }
have eB : tval (slice B 0 WOTS_TW_CHAINS_SIZE) = B.
{ by rewrite -hB slice_size_seq. }
move=> he.
have he' : tval (slice A 0 WOTS_TW_CHAINS_SIZE) =
    tval (slice B 0 WOTS_TW_CHAINS_SIZE) := he.
have hAB : A = B by rewrite -eA -eB he'.
exact: flat_tval_inj (etrans hx (esym hy)) hAB.
Qed.

Definition pk_wit (keys : shrincs_slh_secret_table) (pk : slh_public_key)
    (cm : slh_message) (sg : slh_signature) : option (nat * tcr_msg) :=
  match shrincs_slh_forgery_case keys pk cm sg with
  | Some (CaseColl ad x y) =>
      if slh_wots_pk_class (slh_th_tweak ad) then
        Some (index (hcall_trace ad y) (pk_targets pk.1 keys),
          slh_th_message ad x)
      else None
  | _ => None
  end.

Definition pk_hop : slh_tcr_hop := {|
  hop_cls := slh_wots_pk_class;
  hop_p := slh_wots_count;
  hop_pin := slh_pin_tweak;
  hop_calls := leaves_trace;
  hop_univ := leaves_prog slh_wots_pk_class;
  hop_wit := pk_wit |}.

Lemma pk_hop_targets pp keys :
  hop_targets pk_hop pp keys = pk_targets pp keys.
Proof. by []. Qed.

Lemma pk_wit_ok keys (pk : slh_public_key) (cm : slh_message)
    (sg : slh_signature) j m :
  pk.2 = slh_model_root pk.1 keys ->
  slh_message_valid cm ->
  slh_dsa_verify cm.2 sg cm.1 pk.1 pk.2 ->
  pk_wit keys pk cm sg = Some (j, m) ->
  exists t m0,
    [/\ qnth (pk_targets pk.1 keys) j = Some (t, m0), m != m0 &
        Th pk.1 t m = Th pk.1 t m0].
Proof.
move=> hroot hvalid hver hw.
have hcase := @shrincs_slh_forgery_case_ok keys pk cm sg hroot hver.
rewrite /pk_wit in hw.
case hc: (shrincs_slh_forgery_case keys pk cm sg) => [[ad x y|ad x y]|] in hw hcase;
  try by [].
move: hw.
case hcl: (slh_wots_pk_class (slh_th_tweak ad)) => //.
move=> [hj hm].
case: hcase => hxy hsz hhash hhon.
case: hhon => [[l [t [k [i [jj [hco hi hjj had hy]]]]]] |
  [[l [t [k [hco had hy]]]] | [l [t [k [h [p [hco h0 h9 had hy]]]]]]]].
- by move: hcl; rewrite had.
- clear hc.
  subst j m ad y.
  have hmem := pk_call_mem pk.1 keys l t k hco.
  set e := hcall_trace _ _ in hmem.
  have hix : index e (pk_targets pk.1 keys) < size (pk_targets pk.1 keys).
  { by rewrite index_mem. }
  have [v hv] := qnth_some _ _ hix.
  have hn := qnth_nth e _ _ v hv.
  rewrite nth_index // in hn.
  rewrite -hn in hv.
  exists e.1, e.2.
  split.
  + exact: hv.
  + apply: contra hxy => /eqP he.
    have hs0 : size x = 35 by rewrite hsz size_tuple.
    have hs1 : size (@shrincs_slh_wots_ends shrincs_slh_table pk.1 (l, t, k)
      (shrincs_slh_wots_secrets shrincs_slh_table pk.1 keys (l, t, k))) = 35
      by rewrite size_tuple.
    by rewrite (pk_message_inj _ x _ hs0 hs1 he) eqxx.
  + have e1 := shrincs_slh_sha256_hash_Th pk.1
      (shrincs_slh_wots_pk_address (l, t, k)) x erefl.
    have e2 := shrincs_slh_sha256_hash_Th pk.1
      (shrincs_slh_wots_pk_address (l, t, k))
      (@shrincs_slh_wots_ends shrincs_slh_table pk.1 (l, t, k)
        (shrincs_slh_wots_secrets shrincs_slh_table pk.1 keys (l, t, k))) erefl.
    exact: (etrans (esym e1) (etrans hhash e2)).
- by move: hcl; rewrite had.
Qed.

Lemma pk_hop_ok : slh_tcr_hop_ok pk_hop.
Proof.
split.
- move=> L keys.
  exact: leaves_prog_valid.
- move=> keys.
  exact: kprog_leaves.
- by [].
- move=> pp keys.
  rewrite pk_hop_targets.
  exact: pk_targets_uniq.
- move=> pp keys.
  rewrite pk_hop_targets pk_targets_size.
  exact: leqnn.
- move=> keys pk cm sg j m hroot hv hver hw.
  rewrite pk_hop_targets.
  exact: (@pk_wit_ok keys pk cm sg j m hroot hv hver hw).
Qed.
