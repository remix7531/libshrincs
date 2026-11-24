(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.endpoint

    Agreement of table keys with the literal PRF is required only at the
    addresses queried by the model signer. The recursive agreement predicates
    follow the secret reads in Merkle nodes and authentication paths. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Lia.
From Shrincs Require Import spec schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.slh Require Import params instance model.address
  model.wots model.merkle model.xmss model.fors model.hypertree model.signature
  bridge.nodes bridge.xmss bridge.fors bridge.digest bridge.model bridge.table games.

Set Implicit Arguments.
Unset Strict Implicit.
#[local] Close Scope Z_scope.

Definition slh_key_agrees keys pp sk a :=
  getm keys a = Some (shrincs_slh_sha256_prf pp sk a).

Definition slh_wots_keys_agree keys pp sk a :=
  forall i : 'I_slh_chain_count,
    slh_key_agrees keys pp sk (shrincs_slh_wots_prf_address a i).

Fixpoint slh_node_keys_agree (leaf : nat -> Prop) height index : Prop :=
  if height is h.+1 then
    slh_node_keys_agree leaf h index.*2 /\
    slh_node_keys_agree leaf h index.*2.+1
  else leaf index.

Definition slh_auth_keys_agree (leaf : nat -> Prop) height index :=
  forall j : 'I_height,
    slh_node_keys_agree leaf j (shrincs_slh_sibling (index %/ expn 2 j)).

Definition slh_xmss_keys_agree keys pp sk (a : shrincs_slh_coord) :=
  slh_wots_keys_agree keys pp sk a /\
  slh_auth_keys_agree
    (fun i => slh_wots_keys_agree keys pp sk (a.1.1, a.1.2, i))
    slh_xmss_height a.2.

Definition slh_fors_keys_agree keys pp sk a (indices : shrincs_slh_fors_indices) :=
  forall i : 'I_slh_fors_count,
    let index := shrincs_slh_fors_index indices i in
    slh_key_agrees keys pp sk (shrincs_slh_fors_prf_address a index) /\
    slh_auth_keys_agree
      (fun j => slh_key_agrees keys pp sk (shrincs_slh_fors_prf_address a j))
      slh_fors_height index.

Fixpoint slh_layers_keys_agree keys pp sk count layer index : Prop :=
  if count is n.+1 then
    slh_xmss_keys_agree keys pp sk (shrincs_slh_layer_coord layer index) /\
    slh_layers_keys_agree keys pp sk n layer.+1 (index %/ expn 2 slh_xmss_height)
  else True.

Lemma slh_wots_secrets_agree keys pp sk a :
  slh_wots_keys_agree keys pp sk a ->
  shrincs_slh_wots_secrets shrincs_slh_table pp keys a =
  shrincs_slh_wots_secrets instance.shrincs_slh_sha256 pp sk a.
Proof.
move=> hk.
apply: eq_from_tnth => i.
rewrite /shrincs_slh_wots_secrets !tnth_mktuple.
change (odflt (zeros 16) (getm keys (shrincs_slh_wots_prf_address a i)) =
  shrincs_slh_sha256_prf pp sk (shrincs_slh_wots_prf_address a i)).
by rewrite (hk i).
Qed.

Lemma slh_node_agree (N : eqType) (leaf leaf' : nat -> N)
    (hash : nat -> nat -> N -> N -> N) (reads : nat -> Prop) height index :
  (forall i, reads i -> leaf i = leaf' i) ->
  slh_node_keys_agree reads height index ->
  shrincs_slh_node leaf hash height index = shrincs_slh_node leaf' hash height index.
Proof.
move=> he.
elim: height index => [|height ih] index.
- exact: he.
- move=> [hl hr].
  change (hash height.+1 index
    (shrincs_slh_node leaf hash height index.*2)
    (shrincs_slh_node leaf hash height index.*2.+1) =
    hash height.+1 index
    (shrincs_slh_node leaf' hash height index.*2)
    (shrincs_slh_node leaf' hash height index.*2.+1)).
  by rewrite (ih _ hl) (ih _ hr).
Qed.

Lemma slh_auth_agree (N : eqType) (leaf leaf' : nat -> N)
    (hash : nat -> nat -> N -> N -> N) (reads : nat -> Prop) height index :
  (forall i, reads i -> leaf i = leaf' i) ->
  slh_auth_keys_agree reads height index ->
  shrincs_slh_auth leaf hash height index = shrincs_slh_auth leaf' hash height index.
Proof.
move=> he ha.
rewrite /shrincs_slh_auth.
apply/eq_in_map => j.
rewrite mem_iota add0n => /andP [_ hj].
exact: (@slh_node_agree N leaf leaf' hash reads j _ he (ha (Ordinal hj))).
Qed.

Lemma slh_xmss_leaf_agree keys pp sk a i :
  slh_wots_keys_agree keys pp sk (a.1.1, a.1.2, i) ->
  shrincs_slh_xmss_leaf shrincs_slh_table pp keys a i =
  shrincs_slh_xmss_leaf instance.shrincs_slh_sha256 pp sk a i.
Proof.
move=> hk.
rewrite /shrincs_slh_xmss_leaf (slh_wots_secrets_agree hk).
reflexivity.
Qed.

Lemma slh_xmss_sign_agree keys pp sk a message :
  slh_xmss_keys_agree keys pp sk a ->
  shrincs_slh_xmss_sign shrincs_slh_table pp keys a message =
  shrincs_slh_xmss_sign instance.shrincs_slh_sha256 pp sk a message.
Proof.
move=> [hw ha].
rewrite /shrincs_slh_xmss_sign (slh_wots_secrets_agree hw).
congr (_, _).
apply: val_inj.
exact (@slh_auth_agree (bytes 16)
  (shrincs_slh_xmss_leaf shrincs_slh_table pp keys a)
  (shrincs_slh_xmss_leaf instance.shrincs_slh_sha256 pp sk a)
  (shrincs_slh_xmss_hash shrincs_slh_table pp a)
  (fun i => slh_wots_keys_agree keys pp sk (a.1.1, a.1.2, i))
  slh_xmss_height a.2 (@slh_xmss_leaf_agree keys pp sk a) ha).
Qed.

Lemma slh_fors_leaf_agree keys pp sk a i :
  slh_key_agrees keys pp sk (shrincs_slh_fors_prf_address a i) ->
  shrincs_slh_fors_leaf shrincs_slh_table pp keys a i =
  shrincs_slh_fors_leaf instance.shrincs_slh_sha256 pp sk a i.
Proof.
move=> hk.
rewrite /shrincs_slh_fors_leaf /shrincs_slh_fors_secret.
change (shrincs_slh_sha256_hash pp (shrincs_slh_fors_address a 0 i)
  [:: odflt (zeros 16) (getm keys (shrincs_slh_fors_prf_address a i))] =
  shrincs_slh_sha256_hash pp (shrincs_slh_fors_address a 0 i)
  [:: shrincs_slh_sha256_prf pp sk (shrincs_slh_fors_prf_address a i)]).
by rewrite hk.
Qed.

Lemma slh_fors_sign_agree keys pp sk a indices :
  slh_fors_keys_agree keys pp sk a indices ->
  shrincs_slh_fors_sign shrincs_slh_table pp keys a indices =
  shrincs_slh_fors_sign instance.shrincs_slh_sha256 pp sk a indices.
Proof.
move=> hk.
apply: eq_from_tnth => i.
rewrite /shrincs_slh_fors_sign !tnth_mktuple.
have [hs ha] := hk i.
congr (_, _).
- change (odflt (zeros 16)
    (getm keys (shrincs_slh_fors_prf_address a (shrincs_slh_fors_index indices i))) =
    shrincs_slh_sha256_prf pp sk
      (shrincs_slh_fors_prf_address a (shrincs_slh_fors_index indices i))).
  by rewrite hs.
- apply: val_inj.
  exact (@slh_auth_agree (bytes 16)
    (shrincs_slh_fors_leaf shrincs_slh_table pp keys a)
    (shrincs_slh_fors_leaf instance.shrincs_slh_sha256 pp sk a)
    (shrincs_slh_fors_hash shrincs_slh_table pp a)
    (fun j => slh_key_agrees keys pp sk (shrincs_slh_fors_prf_address a j))
    slh_fors_height (shrincs_slh_fors_index indices i)
    (@slh_fors_leaf_agree keys pp sk a) ha).
Qed.

Lemma slh_xmss_recover_agree pp a message signature :
  shrincs_slh_xmss_recover shrincs_slh_table pp a message signature =
  shrincs_slh_xmss_recover instance.shrincs_slh_sha256 pp a message signature.
Proof.
rewrite /shrincs_slh_xmss_recover /shrincs_slh_xmss_hash
  /shrincs_slh_wots_recover /shrincs_slh_chain
  /shrincs_slh_table /instance.shrincs_slh_sha256
  /table.shrincs_slh_sha256_hash /instance.shrincs_slh_sha256_hash
  /table.shrincs_slh_sha256_digits /instance.shrincs_slh_sha256_digits.
reflexivity.
Qed.

Lemma slh_layers_sign_agree keys pp sk count layer index message :
  slh_layers_keys_agree keys pp sk count layer index ->
  shrincs_slh_layers_sign shrincs_slh_table count pp keys layer index message =
  shrincs_slh_layers_sign instance.shrincs_slh_sha256 count pp sk layer index message.
Proof.
elim: count layer index message => [|count ih] layer index message; first by [].
move=> [hx hr].
cbn [shrincs_slh_layers_sign].
rewrite (slh_xmss_sign_agree message hx).
by rewrite slh_xmss_recover_agree (ih _ _ _ hr).
Qed.

Lemma slh_xmss_hash_agree pp a :
  shrincs_slh_xmss_hash shrincs_slh_table pp a =
  shrincs_slh_xmss_hash instance.shrincs_slh_sha256 pp a.
Proof.
by rewrite /shrincs_slh_xmss_hash /shrincs_slh_table
  /instance.shrincs_slh_sha256 /table.shrincs_slh_sha256_hash
  /instance.shrincs_slh_sha256_hash.
Qed.

Lemma slh_model_root_agree keys pp sk :
  slh_node_keys_agree (fun i => slh_wots_keys_agree keys pp sk (4, 0, i))
    slh_xmss_height 0 ->
  xmss_node sk (uint U32 0) (uint U32 slh_xmss_height) pp (uint U8 4) (uint U64 0) =
  Some (slh_model_root pp keys).
Proof.
move=> hk.
have he : slh_model_root pp keys =
    shrincs_slh_xmss_node instance.shrincs_slh_sha256 pp sk (4, 0, 0) slh_xmss_height 0.
{ rewrite /slh_model_root /shrincs_slh_xmss_node -slh_xmss_hash_agree.
  exact (@slh_node_agree (bytes 16)
    (shrincs_slh_xmss_leaf shrincs_slh_table pp keys (4,0,0))
    (shrincs_slh_xmss_leaf instance.shrincs_slh_sha256 pp sk (4,0,0))
    (shrincs_slh_xmss_hash shrincs_slh_table pp (4,0,0))
    (fun i => slh_wots_keys_agree keys pp sk (4,0,i)) slh_xmss_height 0
    (@slh_xmss_leaf_agree keys pp sk (4,0,0)) hk). }
rewrite he.
have hr : shrincs_slh_spec_node_range slh_xmss_height (Z.of_nat 0).
{ rewrite /shrincs_slh_spec_node_range /slh_xmss_height; cbn; lia. }
exact: (@shrincs_slh_sha256_xmss_node_eq pp sk (4, 0, 0)
  slh_xmss_height 0 hr).
Qed.

Lemma slh_sha256_fors_recover_eq pp a message
    (signature : shrincs_slh_byte_fors_signature) :
  shrincs_slh_fors_recover instance.shrincs_slh_sha256 pp a
    (shrincs_slh_sha256_fors_indices message) signature =
  fors_pubkey_from_sig (shrincs_slh_encode_fors signature) message pp
    (uint U8 a.1.1) (uint U64 a.1.2) (uint U32 a.2).
Proof.
pose roots := [tuple of [seq shrincs_slh_spec_fors_root
  (shrincs_slh_encode_fors signature) message pp a i | i <- iota 0 10]].
have hr : [tuple let index := shrincs_slh_fors_index
      (shrincs_slh_sha256_fors_indices message) i in
    let component := tnth signature i in
    shrincs_slh_merkle_recover
      (shrincs_slh_fors_hash instance.shrincs_slh_sha256 pp a)
      slh_fors_height index component.2
      (slh_hash instance.shrincs_slh_sha256 pp
        (shrincs_slh_fors_address a 0 index) [:: component.1])
    | i < slh_fors_count] = roots.
{ apply: eq_from_tnth => i.
  rewrite tnth_mktuple /roots (shrincs_slh_tnth_map_iota _ (zeros 16)).
  exact: shrincs_slh_sha256_fors_root_eq. }
rewrite /shrincs_slh_fors_recover hr.
rewrite /instance.shrincs_slh_sha256 /instance.shrincs_slh_sha256_hash
  /shrincs_slh_fors_roots_address /shrincs_slh_address_of.
cbn beta iota zeta.
cbn [slh_hash].
rewrite /fors_pubkey_from_sig.
congr (T_k _ _ (slice _ _ _)).
rewrite shrincs_slh_foldl_cat_map cat0s.
rewrite /roots /shrincs_slh_spec_fors_root /shrincs_slh_spec_fors_index.
by rewrite map_comp.
Qed.

Local Definition slh_literal_layer (sk pp : Bytes 16)
    (state : option (Bytes 16 * UInt64 * UInt32 * seq UInt8)) (j : nat) :=
  if state is Some (message, tree, leaf, signature) then
    if xmss_sign message sk leaf pp (uint U8 j) tree is Some component then
      Some (xmss_pubkey_from_sig leaf component message pp (uint U8 j) tree,
        wrepr U64 (wunsigned tree / 512), wrepr U32 (wunsigned tree mod 512),
        signature ++ component)
    else None
  else None.

Lemma slh_leaf_word_range index :
  (0 <= Z.of_nat (index %% expn 2 slh_xmss_height) < 2^32)%Z.
Proof.
have hi : index %% expn 2 slh_xmss_height < 512 by exact: ltn_pmod.
move/ltP: hi => hi.
rewrite /slh_xmss_height in hi *.
lia.
Qed.

Lemma slh_sha256_layers_fold count layer index pp sk message acc :
  (Z.of_nat (index %/ expn 2 slh_xmss_height) < 2^64)%Z ->
  exists message' tree' leaf',
  foldl (slh_literal_layer sk pp)
    (Some (message, uint U64 (index %/ expn 2 slh_xmss_height),
      uint U32 (index %% expn 2 slh_xmss_height), acc)) (iota layer count) =
  Some (message', tree', leaf', acc ++ flatten
    [seq tval (shrincs_slh_encode_xmss s) |
      s <- shrincs_slh_layers_sign instance.shrincs_slh_sha256 count pp sk layer index message]).
Proof.
elim: count layer index message acc => [|count ih] layer index message acc ht.
- exists message, (uint U64 (index %/ expn 2 slh_xmss_height)),
    (uint U32 (index %% expn 2 slh_xmss_height)).
  by rewrite /= cats0.
- cbn [iota foldl].
  rewrite /slh_literal_layer.
  have hl := slh_leaf_word_range index.
  have hs := @shrincs_slh_sha256_xmss_sign_eq pp sk
    (shrincs_slh_layer_coord layer index) message hl.
  rewrite hs.
  cbn beta iota zeta.
  rewrite -(@shrincs_slh_sha256_xmss_recover_eq pp
    (shrincs_slh_layer_coord layer index) message _ hl).
  have ht0 : (0 <= Z.of_nat (index %/ expn 2 slh_xmss_height) < wbase U64)%Z.
  { change (0 <= Z.of_nat (index %/ expn 2 slh_xmss_height) < 2^64)%Z.
    split; first exact: Znat.Nat2Z.is_nonneg.
    exact ht. }
  rewrite (wunsigned_repr_small ht0).
  rewrite -(divnZE (index %/ expn 2 slh_xmss_height) (b:=512) isT)
    -(modnZE (index %/ expn 2 slh_xmss_height) (b:=512) isT).
  have ht' : (Z.of_nat (index %/ expn 2 slh_xmss_height %/ expn 2 slh_xmss_height) < 2^64)%Z.
  { have hd := leq_div (index %/ expn 2 slh_xmss_height) (expn 2 slh_xmss_height).
    move/leP: hd => hd.
    lia. }
  have [m' [t' [l' he]]] := ih layer.+1
    (index %/ expn 2 slh_xmss_height)
    (shrincs_slh_xmss_recover instance.shrincs_slh_sha256 pp
      (shrincs_slh_layer_coord layer index) message
      (shrincs_slh_xmss_sign instance.shrincs_slh_sha256 pp sk
        (shrincs_slh_layer_coord layer index) message))
    (acc ++ shrincs_slh_encode_xmss
      (shrincs_slh_xmss_sign instance.shrincs_slh_sha256 pp sk
        (shrincs_slh_layer_coord layer index) message)) ht'.
  exists m', t', l'.
  rewrite he.
  cbn [shrincs_slh_layers_sign map flatten foldr].
  by rewrite -catA.
Qed.

Definition slh_sign_keys_agree keys (pk : slh_public_key) sk cm R :=
  let: (md, tree, leaf) := slh_dsa_digest_message R pk.1 pk.2 (slh_frame cm) in
  let ti := Z.to_nat (wunsigned tree) in
  let li := Z.to_nat (wunsigned leaf) in
  slh_fors_keys_agree keys pk.1 sk (0, ti, li)
    (shrincs_slh_sha256_fors_indices md) /\
  slh_layers_keys_agree keys pk.1 sk slh_layer_count 0
    (ti * expn 2 slh_xmss_height + li).

Definition slh_sha256_sign sk (pk : slh_public_key) cm R : slh_signature :=
  let: (md, tree, leaf) := slh_dsa_digest_message R pk.1 pk.2 (slh_frame cm) in
  let ti := Z.to_nat (wunsigned tree) in
  let li := Z.to_nat (wunsigned leaf) in
  let a := (0, ti, li) in
  let indices := shrincs_slh_sha256_fors_indices md in
  let fs := shrincs_slh_fors_sign instance.shrincs_slh_sha256 pk.1 sk a indices in
  let node := shrincs_slh_fors_recover instance.shrincs_slh_sha256 pk.1 a indices fs in
  let hs := shrincs_slh_hypertree_sign instance.shrincs_slh_sha256 pk.1 sk
    (ti * expn 2 slh_xmss_height + li) node in
  R ++ shrincs_slh_encode_fors fs ++ shrincs_slh_encode_hypertree hs.

Lemma slh_fors_recover_agree pp a indices signature :
  shrincs_slh_fors_recover shrincs_slh_table pp a indices signature =
  shrincs_slh_fors_recover instance.shrincs_slh_sha256 pp a indices signature.
Proof.
rewrite /shrincs_slh_fors_recover /shrincs_slh_fors_hash
  /shrincs_slh_table /instance.shrincs_slh_sha256
  /table.shrincs_slh_sha256_hash /instance.shrincs_slh_sha256_hash.
reflexivity.
Qed.

Lemma slh_model_sign_agree keys pk sk cm R :
  slh_sign_keys_agree keys pk sk cm R ->
  slh_model_sign keys pk cm R = slh_sha256_sign sk pk cm R.
Proof.
rewrite /slh_sign_keys_agree /slh_model_sign /slh_sha256_sign.
case: slh_dsa_digest_message => [[md tree] leaf] [hf hh].
rewrite (slh_fors_sign_agree hf) slh_fors_recover_agree.
have he message : shrincs_slh_hypertree_sign shrincs_slh_table pk.1 keys
    (Z.to_nat (wunsigned tree) * expn 2 slh_xmss_height + Z.to_nat (wunsigned leaf)) message =
  shrincs_slh_hypertree_sign instance.shrincs_slh_sha256 pk.1 sk
    (Z.to_nat (wunsigned tree) * expn 2 slh_xmss_height + Z.to_nat (wunsigned leaf)) message.
{ apply: val_inj.
  exact: slh_layers_sign_agree message hh. }
by rewrite he.
Qed.

Lemma slh_sha256_hypertree_eq pp sk tree leaf message :
  (Z.of_nat tree < 2^64)%Z -> leaf < expn 2 slh_xmss_height ->
  hypertree_sign message sk pp (uint U64 tree) (uint U32 leaf) =
  Some (shrincs_slh_encode_hypertree
    (shrincs_slh_hypertree_sign instance.shrincs_slh_sha256 pp sk
      (tree * expn 2 slh_xmss_height + leaf) message)).
Proof.
move=> ht hl.
have hd : (tree * expn 2 slh_xmss_height + leaf) %/ expn 2 slh_xmss_height = tree.
{ by rewrite divnMDl // divn_small // addn0. }
have hm : (tree * expn 2 slh_xmss_height + leaf) %% expn 2 slh_xmss_height = leaf.
{ by rewrite modnMDl modn_small. }
have hf := @slh_sha256_layers_fold slh_layer_count 0
  (tree * expn 2 slh_xmss_height + leaf) pp sk message [::].
rewrite hd hm in hf.
have [m' [t' [l' he]]] := hf ht.
rewrite /hypertree_sign.
change ((if foldl (slh_literal_layer sk pp)
    (Some (message, uint U64 tree, uint U32 leaf, [::])) (iota 0 slh_layer_count)
  is Some (_, _, _, signature) then Some (slice signature 0 HYPERTREE_SIGNATURE_SIZE)
  else None) = Some (shrincs_slh_encode_hypertree
    (shrincs_slh_hypertree_sign instance.shrincs_slh_sha256 pp sk
      (tree * expn 2 slh_xmss_height + leaf) message))).
rewrite he cat0s.
set signature := shrincs_slh_hypertree_sign instance.shrincs_slh_sha256 pp sk
  (tree * expn 2 slh_xmss_height + leaf) message.
have hc : flatten [seq tval (shrincs_slh_encode_xmss s) |
    s <- shrincs_slh_layers_sign instance.shrincs_slh_sha256 slh_layer_count pp sk 0
      (tree * expn 2 slh_xmss_height + leaf) message] =
    tval (shrincs_slh_encode_hypertree signature).
{ by rewrite /shrincs_slh_encode_hypertree /concat /signature
    /shrincs_slh_hypertree_sign map_comp. }
by rewrite hc slice_all.
Qed.

Lemma slh_uint_nat ws (x : word ws) : uint ws (Z.to_nat (wunsigned x)) = x.
Proof.
rewrite /uint Znat.Z2Nat.id.
- exact: (wunsigned_range x).1.
- exact: wrepr_unsigned.
Qed.

Lemma slh_sha256_sign_eq sk sk_prf pk cm random R :
  size cm.1 <= 255 ->
  PRF_msg_sl sk_prf (if random is Some r then r else pk.1) (slh_frame cm) = Some R ->
  slh_dsa_sign cm.2 cm.1 sk sk_prf pk.1 pk.2 random =
  Some (slice (slh_sha256_sign sk pk cm R) 0 SPHX_SIGNATURE_SIZE).
Proof.
move=> hctx hr.
rewrite /slh_dsa_sign hctx -/(slh_frame cm) hr /slh_sha256_sign.
case hdig: slh_dsa_digest_message => [[md tree] leaf].
have hd := shrincs_slh_spec_digest_range R pk.1 pk.2 (slh_frame cm).
change (let: (_, t, l) := slh_dsa_digest_message R pk.1 pk.2 (slh_frame cm) in
  (0 <= wunsigned t < 2^36)%Z /\ (0 <= wunsigned l < 2^9)%Z) in hd.
rewrite hdig in hd.
have [ht hl] := hd.
set a := (0, Z.to_nat (wunsigned tree), Z.to_nat (wunsigned leaf)).
have hf := @shrincs_slh_sha256_fors_sign_eq pk.1 sk a md.
rewrite /a !slh_uint_nat in hf.
rewrite hf.
have hrec := @slh_sha256_fors_recover_eq pk.1 a md
  (shrincs_slh_fors_sign instance.shrincs_slh_sha256 pk.1 sk a
    (shrincs_slh_sha256_fors_indices md)).
rewrite /a !slh_uint_nat in hrec.
rewrite -hrec.
have ht' : (Z.of_nat (Z.to_nat (wunsigned tree)) < 2^64)%Z.
{ rewrite Znat.Z2Nat.id; lia. }
have hl' : Z.to_nat (wunsigned leaf) < expn 2 slh_xmss_height.
{ apply/ltP.
  change (Z.to_nat (wunsigned leaf) < 512)%coq_nat.
  lia. }
have hh := @slh_sha256_hypertree_eq pk.1 sk
  (Z.to_nat (wunsigned tree)) (Z.to_nat (wunsigned leaf))
  (shrincs_slh_fors_recover instance.shrincs_slh_sha256 pk.1 a
    (shrincs_slh_sha256_fors_indices md)
    (shrincs_slh_fors_sign instance.shrincs_slh_sha256 pk.1 sk a
      (shrincs_slh_sha256_fors_indices md))) ht' hl'.
rewrite !slh_uint_nat in hh.
rewrite hh.
by rewrite slice_all.
Qed.

(** A matching table and matching message randomizer reproduce the literal
    signer. Agreement covers only the finite secret reads of this signature. *)
Lemma slh_model_sign_literal keys sk sk_prf pk cm random R :
  size cm.1 <= 255 ->
  slh_sign_keys_agree keys pk sk cm R ->
  PRF_msg_sl sk_prf (if random is Some r then r else pk.1) (slh_frame cm) = Some R ->
  slh_dsa_sign cm.2 cm.1 sk sk_prf pk.1 pk.2 random =
  Some (slice (slh_model_sign keys pk cm R) 0 SPHX_SIGNATURE_SIZE).
Proof.
move=> hctx hk hr.
rewrite (slh_model_sign_agree hk).
exact: slh_sha256_sign_eq hctx hr.
Qed.

Lemma slh_model_sign_length keys pk cm R :
  size (slh_model_sign keys pk cm R) = SPHX_SIGNATURE_SIZE.
Proof.
have hlen (fs : Bytes FORS_SIGNATURE_SIZE) (hs : Bytes HYPERTREE_SIGNATURE_SIZE) :
    size (R ++ fs ++ hs) = SPHX_SIGNATURE_SIZE.
{ by rewrite !size_cat !size_tuple. }
rewrite /slh_model_sign.
case: slh_dsa_digest_message => [[md tree] leaf].
exact: hlen.
Qed.

Lemma slh_model_sign_slice keys pk cm R :
  tval (slice (slh_model_sign keys pk cm R) 0 SPHX_SIGNATURE_SIZE) =
  slh_model_sign keys pk cm R.
Proof.
pose signature : Bytes SPHX_SIGNATURE_SIZE :=
  Tuple (introT eqP (slh_model_sign_length keys pk cm R)).
change (tval (slice signature 0 SPHX_SIGNATURE_SIZE) = tval signature).
by rewrite slice_all.
Qed.

Lemma slh_model_sign_literal_bytes keys sk sk_prf pk cm random R :
  size cm.1 <= 255 ->
  slh_sign_keys_agree keys pk sk cm R ->
  PRF_msg_sl sk_prf (if random is Some r then r else pk.1) (slh_frame cm) = Some R ->
  omap (fun signature : Bytes SPHX_SIGNATURE_SIZE => tval signature)
    (slh_dsa_sign cm.2 cm.1 sk sk_prf pk.1 pk.2 random) =
  Some (slh_model_sign keys pk cm R).
Proof.
move=> hctx hk hr.
rewrite (slh_model_sign_literal hctx hk hr).
rewrite /omap /obind /oapp.
by rewrite slh_model_sign_slice.
Qed.
