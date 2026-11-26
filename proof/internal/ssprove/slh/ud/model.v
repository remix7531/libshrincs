(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.model

    The chain-override hybrid of the stateless model. Node [n] of chain [i]
    of a key is a fresh value of the override table when [n <= s] and [n] is
    at most the digit of the key's message (chains are re-rooted at their
    digits, as in the one-time proof). An empty table gives the
    typed model. Messages are computed bottom-up: the message of a layer-zero
    key is the FORS public key and that of a higher key is the root of the
    tree below, built from the hybrid chains. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  model.merkle model.xmss model.hypertree model.fors bridge.table games.

Import PackageNotation.
#[local] Open Scope package_scope.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

(** The fresh values of the override live in the key table at the tag-7
    addresses [(layer, tree, 7, keypair, chain, node)]. *)
Definition ud_address (a : shrincs_slh_coord) (i n : nat) :
    shrincs_slh_secret_address :=
  (a.1.1, a.1.2, 7, a.2, i, n).

(** The override values read from the key table. *)
Definition ud_lookup (keys : shrincs_slh_secret_table)
    (a : shrincs_slh_coord) (i n : nat) : option (bytes 16) :=
  getm keys (ud_address a i n).

(** Digit [i] of the encoding of [m]. *)
Definition ud_digit (m : bytes 16) (i : nat) : nat :=
  odflt 0 (omap (fun j : 'I_slh_chain_count =>
    nat_of_ord (tnth (slh_encode shrincs_slh_table m) j)) (insub i)).

Section Ud.
Context (s : nat) (Y : shrincs_slh_coord -> nat -> nat -> option (bytes 16))
  (keys : shrincs_slh_secret_table) (pp : bytes 16).

(** Chains are re-rooted at [min s d]: the root is the override value (or the
    secret at position zero, or the honest chain value if the table has no
    entry) and the nodes above it are plain hash steps. *)
Definition ud_chain_root (a : shrincs_slh_coord) (i d : nat) (x0 : bytes 16) :
    bytes 16 :=
  if minn s d == 0 then x0
  else odflt (shrincs_slh_chain shrincs_slh_table pp a i x0 0 (minn s d))
    (Y a i (minn s d)).

(** Node [j >= min s d] of chain [i] of key [a] with signed digit [d]. *)
Definition ud_chain_node (a : shrincs_slh_coord) (i d : nat) (x0 : bytes 16)
    (j : nat) : bytes 16 :=
  shrincs_slh_chain shrincs_slh_table pp a i (ud_chain_root a i d x0)
    (minn s d) (j - minn s d).

Lemma ud_chain_node_empty (a : shrincs_slh_coord) i d x0 j :
  s = 0 ->
  ud_chain_node a i d x0 j =
  shrincs_slh_chain shrincs_slh_table pp a i x0 0 j.
Proof.
move=> hs0.
rewrite /ud_chain_node /ud_chain_root hs0 min0n /=.
rewrite subn0.
reflexivity.
Qed.

Definition ud_secret (a : shrincs_slh_coord)
    (i : nat) : bytes 16 :=
  odflt (zeros 16) (getm keys (shrincs_slh_wots_prf_address a i)).

(** Chain ends of the key [a] that signs [m]. *)
Definition ud_ends (a : shrincs_slh_coord) (m : bytes 16) : seq (bytes 16) :=
  [seq ud_chain_node a i (ud_digit m i) (ud_secret a i) slh_chain_base.-1
    | i <- iota 0 slh_chain_count].

Definition ud_leaf (a : shrincs_slh_coord) (m : bytes 16) : bytes 16 :=
  shrincs_slh_sha256_hash pp (shrincs_slh_wots_pk_address a) (ud_ends a m).

(** Node [(h, p)] of the tree [(l, t)]; [msgf] gives the message of every
    key by its combined index. *)
Fixpoint ud_xnode (msgf : nat -> bytes 16) (l t h p : nat) : bytes 16 :=
  match h with
  | 0 => ud_leaf (l, t, p) (msgf (addn (muln t (expn 2 slh_xmss_height)) p))
  | h'.+1 =>
      shrincs_slh_sha256_hash pp (shrincs_slh_xmss_address (l, t, 0) h'.+1 p)
        [:: ud_xnode msgf l t h' p.*2; ud_xnode msgf l t h' p.*2.+1]
  end.

(** The message of the key with combined index [idx] at layer [layer]. *)
Fixpoint ud_msg (layer : nat) : nat -> bytes 16 :=
  match layer with
  | 0 => fun idx =>
      @shrincs_slh_fors_public shrincs_slh_table pp keys
        (0, idx %/ expn 2 slh_xmss_height, idx %% expn 2 slh_xmss_height)
  | l.+1 => fun idx => ud_xnode (ud_msg l) l idx slh_xmss_height 0
  end.

Definition ud_root : bytes 16 :=
  ud_xnode (ud_msg 4) 4 0 slh_xmss_height 0.
(** Signing in the hybrid: the revealed chain nodes and the authentication
    paths are those of the hybrid. *)
Definition ud_wots_sign (a : shrincs_slh_coord) (m : bytes 16) :
    shrincs_slh_wots_signature shrincs_slh_table :=
  [tuple ud_chain_node a i (ud_digit m i) (ud_secret a i) (ud_digit m i)
    | i < slh_chain_count].

Definition ud_auth (layer t p : nat) : seq (bytes 16) :=
  [seq ud_xnode (ud_msg layer) layer t j (shrincs_slh_sibling (p %/ 2 ^ j))
    | j <- iota 0 slh_xmss_height].

Lemma ud_auth_size layer t p : size (ud_auth layer t p) = slh_xmss_height.
Proof. by rewrite /ud_auth size_map size_iota. Qed.

Definition ud_xmss_sign (a : shrincs_slh_coord) (m : bytes 16) :
    shrincs_slh_xmss_signature shrincs_slh_table :=
  (ud_wots_sign a m,
   Tuple (introT eqP (ud_auth_size a.1.1 a.1.2 a.2))).

Fixpoint ud_layers_sign (count layer index : nat) (m : bytes 16) :
    seq (shrincs_slh_xmss_signature shrincs_slh_table) :=
  if count is count'.+1 then
    let a := shrincs_slh_layer_coord layer index in
    let sg := ud_xmss_sign a m in
    sg :: ud_layers_sign count' layer.+1 (index %/ 2 ^ slh_xmss_height)
      (shrincs_slh_xmss_recover shrincs_slh_table pp a m sg)
  else [::].

Lemma ud_layers_sign_length count layer index m :
  size (ud_layers_sign count layer index m) = count.
Proof. by elim: count layer index m => [|c ih] layer index m //=; rewrite ih. Qed.

Definition ud_hypertree_sign (index : nat) (m : bytes 16) :
    shrincs_slh_hypertree_signature shrincs_slh_table :=
  Tuple (introT eqP (ud_layers_sign_length slh_layer_count 0 index m)).

End Ud.

Section UdBaseline.
Context (Y : shrincs_slh_coord -> nat -> nat -> option (bytes 16))
  (pp : bytes 16) (keys : shrincs_slh_secret_table).

Lemma ud_leaf_empty (a : shrincs_slh_coord) (m : bytes 16) :
  ud_leaf 0 Y keys pp a m =
  shrincs_slh_wots_public shrincs_slh_table pp a
    (shrincs_slh_wots_secrets shrincs_slh_table pp keys a).
Proof.
rewrite /ud_leaf /shrincs_slh_wots_public /ud_ends.
change (slh_hash shrincs_slh_table pp (shrincs_slh_wots_pk_address a) _) with
  (shrincs_slh_sha256_hash pp (shrincs_slh_wots_pk_address a)
    (tval [tuple shrincs_slh_chain shrincs_slh_table pp a i
                   (tnth (shrincs_slh_wots_secrets shrincs_slh_table pp keys a) i)
                   0 slh_chain_base.-1
          | i < slh_chain_count])).
congr (shrincs_slh_sha256_hash pp _ _).
apply: (eq_from_nth (x0 := zeros 16)).
- by rewrite size_map size_iota size_tuple.
- move=> i hi.
  rewrite size_map size_iota in hi.
  rewrite (nth_map 0) ?size_iota // nth_iota // add0n.
  have hi' : i < slh_chain_count := hi.
  rewrite -[i]/(nat_of_ord (Ordinal hi')) -tnth_nth.
  rewrite ud_chain_node_empty.
  + reflexivity.
  + rewrite tnth_mktuple /shrincs_slh_wots_secrets tnth_mktuple.
    reflexivity.
Qed.

Lemma ud_xnode_empty (msgf : nat -> bytes 16) l t h p :
  ud_xnode 0 Y keys pp msgf l t h p =
  shrincs_slh_xmss_node shrincs_slh_table pp keys (l, t, 0) h p.
Proof.
elim: h p => [|h ih] p.
- rewrite /= ud_leaf_empty.
  reflexivity.
- rewrite /= !ih.
  reflexivity.
Qed.

Lemma ud_root_empty :
  ud_root 0 Y keys pp = slh_model_root pp keys.
Proof. exact: ud_xnode_empty. Qed.

Lemma ud_msg_empty l idx :
  ud_msg 0 Y keys pp l.+1 idx =
  shrincs_slh_xmss_node shrincs_slh_table pp keys (l, idx, 0) slh_xmss_height 0.
Proof. exact: ud_xnode_empty. Qed.

Lemma ud_digit_tnth (m : bytes 16) (i : 'I_slh_chain_count) :
  ud_digit m i = nat_of_ord (tnth (slh_encode shrincs_slh_table m) i).
Proof.
rewrite /ud_digit.
have -> : insub (nat_of_ord i) = Some i.
{ by rewrite insubT /= ?ltn_ord => // h; congr Some; apply: val_inj. }
reflexivity.
Qed.

Lemma ud_wots_sign_empty (a : shrincs_slh_coord) (m : bytes 16) :
  ud_wots_sign 0 Y keys pp a m =
  shrincs_slh_wots_sign shrincs_slh_table pp a m
    (shrincs_slh_wots_secrets shrincs_slh_table pp keys a).
Proof.
apply: eq_from_tnth => i.
rewrite /ud_wots_sign /shrincs_slh_wots_sign !tnth_mktuple.
rewrite ud_chain_node_empty.
- reflexivity.
- rewrite ud_digit_tnth /shrincs_slh_wots_secrets tnth_mktuple.
  reflexivity.
Qed.

Lemma ud_xmss_sign_empty (a : shrincs_slh_coord) (m : bytes 16) :
  ud_xmss_sign 0 Y keys pp a m =
  shrincs_slh_xmss_sign shrincs_slh_table pp keys a m.
Proof.
rewrite /ud_xmss_sign /shrincs_slh_xmss_sign ud_wots_sign_empty.
congr pair.
apply: val_inj => /=.
rewrite /ud_auth /shrincs_slh_auth.
apply: eq_map => j.
change (shrincs_slh_node _ _ _ _) with
  (shrincs_slh_xmss_node shrincs_slh_table pp keys a j
    (shrincs_slh_sibling (a.2 %/ 2 ^ j))).
exact: ud_xnode_empty.
Qed.

Lemma ud_layers_sign_empty count layer index m :
  ud_layers_sign 0 Y keys pp count layer index m =
  shrincs_slh_layers_sign shrincs_slh_table count pp keys layer index m.
Proof.
elim: count layer index m => [|c ih] layer index m //=.
by rewrite ud_xmss_sign_empty ih.
Qed.

Lemma ud_hypertree_sign_empty index m :
  ud_hypertree_sign 0 Y keys pp index m =
  shrincs_slh_hypertree_sign shrincs_slh_table pp keys index m.
Proof.
apply: val_inj.
exact: ud_layers_sign_empty.
Qed.

End UdBaseline.
