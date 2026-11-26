(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.wf

    The WOTS-branch predicate of the stateless forgery classifier, as a view
    filter. Walking the layers of the forged hypertree signature, some
    instance recovers the chain ends of the world's honest key from the forged
    WOTS signature while the forged message differs from the honest one.
    Entry: the chain cases of the classifier of the real world imply it. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.slh Require Import params instance model.address
  model.wots model.merkle model.xmss model.fors model.hypertree model.signature
  bridge.table bridge.model bridge.verify games wots.classes sampling.th_form
  hypertree.layer hypertree.classify hypertree.forgery ud.model ud.games.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

(** The walk over the layers of the forged hypertree signature. *)
Fixpoint slh_wf_walk (view : slh_view) (pp : bytes 16) (layer index : nat)
    (m : bytes 16)
    (sg : seq (shrincs_slh_xmss_signature shrincs_slh_table)) : bool :=
  match sg with
  | [::] => false
  | c :: rest =>
      let a := shrincs_slh_layer_coord layer index in
      slh_wf_walk view pp layer.+1 (index %/ 2 ^ slh_xmss_height)
        (shrincs_slh_xmss_recover shrincs_slh_table pp a m c) rest ||
      ((tval (@shrincs_slh_wots_ends_of_sig shrincs_slh_table pp a m c.1) ==
          (view a).1.1) && (m != (view a).1.2))
  end.

(** The forged hypertree path of a signature, decoded as the verifier does. *)
Definition slh_forgery_path (pk : slh_public_key) (cm : slh_message)
    (signature : seq UInt8) :
    option (nat * bytes 16 *
      seq (shrincs_slh_xmss_signature shrincs_slh_table)) :=
  if size cm.1 <= 255 then
    let framed := int_to_bytes (uint U8 0) 1 ++
      int_to_bytes (uint U8 (size cm.1)) 1 ++ cm.1 ++ cm.2 in
    if (size signature == SPHX_SIGNATURE_SIZE) &&
        Z.leb (Z.of_nat (size framed)) (Z.sub (Z.pow 2 61) 49) then
      let R := slice signature 0 16 in
      let: (digest, tree, leaf) := slh_dsa_digest_message R pk.1 pk.2 framed in
      let a := (0, Z.to_nat (wunsigned tree), Z.to_nat (wunsigned leaf)) in
      let fs := shrincs_slh_decode_fors (slice signature 16 FORS_SIGNATURE_SIZE) in
      let node := shrincs_slh_fors_recover shrincs_slh_sha256 pk.1 a
        (shrincs_slh_sha256_fors_indices digest) fs in
      let hs := shrincs_slh_decode_hypertree
        (slice signature (16 + FORS_SIGNATURE_SIZE) HYPERTREE_SIGNATURE_SIZE) in
      Some (shrincs_slh_digest_index tree leaf, node, tval hs)
    else None
  else None.

Definition slh_wf (view : slh_view) (pk : slh_public_key) (cm : slh_message)
    (sg : slh_signature) : bool :=
  match slh_forgery_path pk cm sg with
  | Some (idx, node, hs) => slh_wf_walk view pk.1 0 idx node hs
  | None => false
  end.

(** The chain cases of the classifier. *)
Definition slh_chain_case_of {P : slh_params} (c : slh_case P) : bool :=
  match c with
  | CaseColl ad _ _ => slh_wots_hash_class (slh_th_tweak ad)
  | CasePre _ _ _ => true
  end.

Lemma not_hash_class_xmss a h i :
  slh_wots_hash_class (slh_th_tweak (shrincs_slh_xmss_address a h i)) = false.
Proof.
rewrite /slh_wots_hash_class /=.
exact: (erefl : (SL_XMSS_TREE == SL_WOTS_TW_HASH) = false).
Qed.

Lemma not_hash_class_pk a :
  slh_wots_hash_class (slh_th_tweak (shrincs_slh_wots_pk_address a)) = false.
Proof.
rewrite /slh_wots_hash_class /=.
exact: (erefl : (SL_WOTS_TW_PK == SL_WOTS_TW_HASH) = false).
Qed.

Section Entry.
Context (P : slh_params) (pp : slh_PP P) (sk : slh_Key P).

Lemma merkle_case_not_chain l t k wl auth c :
  shrincs_slh_merkle_case pp sk l t k wl auth = Some c ->
  slh_chain_case_of c = false.
Proof.
rewrite /shrincs_slh_merkle_case.
case: (ohead _) => [j|] //=.
case=> <- /=.
exact: not_hash_class_xmss.
Qed.

Lemma layer_case_chain l t k M m c cs :
  shrincs_slh_layer_case pp sk l t k M m c = Some cs ->
  slh_chain_case_of cs ->
  shrincs_slh_wots_ends_of_sig pp (l, t, k) m c.1 =
    shrincs_slh_wots_ends pp (l, t, k) (shrincs_slh_wots_secrets P pp sk (l, t, k)) /\
  m != M.
Proof.
rewrite /shrincs_slh_layer_case.
case: ifP => hwl.
- move=> h hc.
  by move: (merkle_case_not_chain h) hc => ->.
- case: ifP => hends.
  + move=> h; case: h => <- hc.
    by move: hc; rewrite /slh_chain_case_of not_hash_class_pk.
  + case: ifP => hm // _ _.
    split => //.
    by move/negbFE/eqP: hends.
Qed.
End Entry.

Lemma succ_neq0 n : n.+1 = 0 -> False.
Proof. by []. Qed.

Section HtEntry.
Context (view : slh_view) (pp : bytes 16) (keys : shrincs_slh_secret_table)
  (M0 : bytes 16).
Context (hends : forall a,
  (view a).1.1 = tval (@shrincs_slh_wots_ends shrincs_slh_table pp a
    (shrincs_slh_wots_secrets shrincs_slh_table pp keys a))).
Context (hmsg : forall l index,
  (view (shrincs_slh_layer_coord l.+1 index)).1.2 =
  shrincs_slh_xmss_node shrincs_slh_table pp keys (l, index, 0) slh_xmss_height 0).

Lemma ht_case_wf sg :
  forall layer index m cs,
  (layer = 0 -> (view (shrincs_slh_layer_coord 0 index)).1.2 = M0) ->
  @shrincs_slh_ht_case shrincs_slh_table pp keys M0 layer index m sg = Some cs ->
  slh_chain_case_of cs ->
  slh_wf_walk view pp layer index m sg.
Proof.
elim: sg => [|c rest ih] layer index m cs h0 //=.
set a := shrincs_slh_layer_coord layer index.
case hr: (@shrincs_slh_ht_case shrincs_slh_table pp keys M0 layer.+1 _ _ rest) => [cs'|].
- move=> [<-] hc.
  rewrite (ih _ _ _ cs' (fun e => False_ind _ (succ_neq0 e)) hr hc) /=.
  by [].
- move=> hl hc.
  have [he hne] := layer_case_chain hl hc.
  apply/orP; right; apply/andP; split.
  + have he' : @shrincs_slh_wots_ends_of_sig shrincs_slh_table pp a m c.1 =
      @shrincs_slh_wots_ends shrincs_slh_table pp a
        (shrincs_slh_wots_secrets shrincs_slh_table pp keys a) := he.
    apply/eqP; rewrite (hends a).
    by rewrite -he'.
  + have hM : forall layer0 (h00 : layer0 = 0 ->
        (view (shrincs_slh_layer_coord 0 index)).1.2 = M0),
      (view (shrincs_slh_layer_coord layer0 index)).1.2 =
      @shrincs_slh_honest_message shrincs_slh_table pp keys M0 layer0 index.
    { move=> layer0 h00; case: layer0 h00 => [|l] h00.
      - exact: h00 erefl.
      - exact: hmsg l index. }
    by rewrite (hM layer h0).
Qed.
End HtEntry.

(* ------------------------------------------------------------------ *)
(** ** Entry: the view of the baseline hybrid *)

Local Opaque shrincs_slh_chain shrincs_slh_sha256_hash.

Lemma ud_ends_empty Y pp keys a m :
  ud_ends 0 Y keys pp a m =
  tval (@shrincs_slh_wots_ends shrincs_slh_table pp a
    (shrincs_slh_wots_secrets shrincs_slh_table pp keys a)).
Proof.
rewrite /ud_ends.
apply: (eq_from_nth (x0 := zeros 16)).
- by rewrite size_map size_iota size_tuple.
- move=> i hi.
  rewrite size_map size_iota in hi.
  rewrite (nth_map 0) ?size_iota // nth_iota // add0n.
  have hi' : i < slh_chain_count := hi.
  rewrite -[i]/(nat_of_ord (Ordinal hi')) -tnth_nth.
  rewrite ud_chain_node_empty.
  + reflexivity.
  + rewrite /shrincs_slh_wots_ends tnth_mktuple /shrincs_slh_wots_secrets
      tnth_mktuple.
    reflexivity.
Qed.

Lemma ud_view_ends keys pp a :
  (slh_ud_view 0 keys pp a).1.1 =
  tval (@shrincs_slh_wots_ends shrincs_slh_table pp a
    (shrincs_slh_wots_secrets shrincs_slh_table pp keys a)).
Proof. exact: ud_ends_empty. Qed.

Lemma ud_view_msg keys pp l index :
  (slh_ud_view 0 keys pp (shrincs_slh_layer_coord l.+1 index)).1.2 =
  shrincs_slh_xmss_node shrincs_slh_table pp keys (l, index, 0) slh_xmss_height 0.
Proof.
rewrite /slh_ud_view /= /shrincs_slh_layer_coord /=.
rewrite -divn_eq.
exact: ud_msg_empty.
Qed.

Local Opaque shrincs_slh_fors_recover shrincs_slh_decode_fors
  shrincs_slh_decode_hypertree shrincs_slh_sha256_fors_indices
  shrincs_slh_fors_public slh_dsa_digest_message slice.

Theorem slh_wf_entry keys pk cm sg :
  (match shrincs_slh_forgery_case keys pk cm sg with
   | Some cs => slh_chain_case_of cs
   | None => false
   end) ->
  slh_wf (slh_ud_view 0 keys pk.1) pk cm sg.
Proof.
rewrite /shrincs_slh_forgery_case /slh_wf /slh_forgery_path.
case hs: (size cm.1 <= 255) => //.
case hc: ((size sg == SPHX_SIGNATURE_SIZE) && _) => //.
case hd: (slh_dsa_digest_message _ _ _ _) => [[digest tree] leaf].
cbv zeta iota.
have [htr hlf] := shrincs_slh_digest_ranges hd.
set a0 := (0, Z.to_nat (wunsigned tree), Z.to_nat (wunsigned leaf)).
set idx := shrincs_slh_digest_index tree leaf.
have [hq hr] := @shrincs_slh_digest_index_parts tree leaf
  (conj (proj1 hlf) (proj2 hlf)).
move=> hcase.
case hht: (@shrincs_slh_ht_case shrincs_slh_table pk.1 keys
  (shrincs_slh_fors_public shrincs_slh_table pk.1 keys a0) 0 idx
  (shrincs_slh_fors_recover shrincs_slh_sha256 pk.1 a0
    (shrincs_slh_sha256_fors_indices digest)
    (shrincs_slh_decode_fors (slice sg 16 FORS_SIGNATURE_SIZE)))
  (shrincs_slh_decode_hypertree
    (slice sg (16 + FORS_SIGNATURE_SIZE) HYPERTREE_SIGNATURE_SIZE))) => [cs|];
  rewrite hht in hcase => //.
have e1 : idx %/ expn 2 slh_xmss_height = Z.to_nat (wunsigned tree) := hq.
have e2 : idx %% expn 2 slh_xmss_height = Z.to_nat (wunsigned leaf) := hr.
have h0 : (slh_ud_view 0 keys pk.1 (shrincs_slh_layer_coord 0 idx)).1.2 =
    shrincs_slh_fors_public shrincs_slh_table pk.1 keys a0.
{ rewrite /slh_ud_view /shrincs_slh_layer_coord /=.
  rewrite -divn_eq /= e1 e2.
  reflexivity. }
apply: (ht_case_wf (ud_view_ends keys pk.1) (ud_view_msg keys pk.1)
  (fun _ => h0) hht hcase).
Qed.

(* ------------------------------------------------------------------ *)
(** ** The instance of the walk *)

Fixpoint slh_wf_inst (view : slh_view) (pp : bytes 16) (layer index : nat)
    (m : bytes 16)
    (sg : seq (shrincs_slh_xmss_signature shrincs_slh_table)) :
    option (shrincs_slh_coord * bytes 16 *
      shrincs_slh_wots_signature shrincs_slh_table) :=
  match sg with
  | [::] => None
  | c :: rest =>
      let a := shrincs_slh_layer_coord layer index in
      match slh_wf_inst view pp layer.+1 (index %/ 2 ^ slh_xmss_height)
        (shrincs_slh_xmss_recover shrincs_slh_table pp a m c) rest with
      | Some r => Some r
      | None =>
          if (tval (@shrincs_slh_wots_ends_of_sig shrincs_slh_table pp a m c.1) ==
              (view a).1.1) && (m != (view a).1.2)
          then Some (a, m, c.1) else None
      end
  end.

Lemma slh_wf_walk_inst view pp sg layer index m :
  slh_wf_walk view pp layer index m sg =
  isSome (slh_wf_inst view pp layer index m sg).
Proof.
elim: sg layer index m => [|c rest ih] layer index m //=.
rewrite ih.
case: (slh_wf_inst _ _ _ _ _ rest) => [r|] //=.
by case: ifP.
Qed.

Lemma slh_wf_inst_spec view pp sg :
  forall layer index m a m' s,
  slh_wf_inst view pp layer index m sg = Some (a, m', s) ->
  tval (@shrincs_slh_wots_ends_of_sig shrincs_slh_table pp a m' s) =
    (view a).1.1 /\ m' != (view a).1.2.
Proof.
elim: sg => [|c rest ih] layer index m a m' s //=.
case hr: (slh_wf_inst _ _ _ _ _ rest) => [r|].
- by move=> [e]; rewrite e in hr; exact: ih hr.
- case: ifP => // /andP [/eqP he hne] [<- <- <-].
  by split.
Qed.

Lemma slh_wf_inst_ok view pp sg :
  forall layer index m a m' s,
  layer + size sg <= slh_layer_count ->
  index < expn 2 (muln slh_xmss_height (slh_layer_count - layer)) ->
  slh_wf_inst view pp layer index m sg = Some (a, m', s) ->
  slh_coord_ok a.1.1 a.1.2 a.2.
Proof.
elim: sg => [|c rest ih] layer index m a m' s hlen hidx //=.
have hl : layer < slh_layer_count.
{ by apply: leq_trans hlen; rewrite /= addnS ltnS leq_addr. }
have [hco hidx'] := shrincs_slh_index_step hl hidx.
have hlen' : layer.+1 + size rest <= slh_layer_count by rewrite addSnnS.
case hr: (slh_wf_inst _ _ _ _ _ rest) => [r|].
- by move=> [e]; rewrite e in hr; exact: ih _ _ _ _ _ _ hlen' hidx' hr.
- case: ifP => // _ [<- _ _].
  exact: hco.
Qed.
