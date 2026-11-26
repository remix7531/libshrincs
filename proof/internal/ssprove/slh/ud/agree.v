(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.agree

    Agreement of the hybrid [s] on a table [G] with the hybrid [s+1] on a
    table [R]. A chain of digit [d] agrees when the roots of the two worlds
    relate: below the leg ([d <= s]) the roots are equal, above it the root
    of the world [s+1] is the hash step of the root of the world [s]. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  model.merkle model.xmss model.fors model.hypertree bridge.table games
  ud.model ud.games ud.correct.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma minn_r m n : n <= m -> minn m n = n.
Proof. by rewrite /minn ltnNge => ->. Qed.

Lemma minn_l m n : m <= n -> minn m n = m.
Proof. by move=> h; rewrite minnC; exact: minn_r. Qed.

Section Agree.
Context (s : nat) (pp : bytes 16).
Context (YG YR : shrincs_slh_coord -> nat -> nat -> option (bytes 16)).

(** The chain agrees at digit [d] from the secrets [xG] and [xR]. *)
Definition chain_agree (a : shrincs_slh_coord) (i d : nat) (xG xR : bytes 16) :
    Prop :=
  if d <= s
  then ud_chain_root s YG pp a i d xG = ud_chain_root s.+1 YR pp a i d xR
  else ud_chain_root s.+1 YR pp a i d xR =
    shrincs_slh_chain shrincs_slh_table pp a i
      (ud_chain_root s YG pp a i d xG) s 1.

Lemma ud_chain_node_agree (a : shrincs_slh_coord) i d xG xR j :
  chain_agree a i d xG xR -> (d <= s \/ s < j) ->
  ud_chain_node s.+1 YR pp a i d xR j = ud_chain_node s YG pp a i d xG j.
Proof.
rewrite /chain_agree /ud_chain_node.
case hd: (d <= s) => hag hj.
- have e1 : minn s d = d := minn_r hd.
  have e2 : minn s.+1 d = d := minn_r (leq_trans hd (leqnSn s)).
  rewrite e1 e2.
  rewrite hag.
  reflexivity.
- have hsd : s < d by rewrite ltnNge hd.
  have hsj : s < j.
  { case: hj => [h|h]; last exact: h.
    by rewrite h in hd. }
  have e1 : minn s d = s := minn_l (ltnW hsd).
  have e2 : minn s.+1 d = s.+1 := minn_l hsd.
  rewrite e1 e2.
  rewrite hag.
  have e3 : subn j s = addn 1 (subn j s.+1).
  { by rewrite add1n subnS prednK // subn_gt0. }
  rewrite e3.
  rewrite /shrincs_slh_chain chainc_cat.
  have e4 : addn s 1 = s.+1 by rewrite addn1.
  rewrite e4.
  reflexivity.
Qed.

Context (keysG keysR : shrincs_slh_secret_table).

Definition key_agree (a : shrincs_slh_coord) (m : bytes 16) : Prop :=
  forall i, i < slh_chain_count ->
  chain_agree a i (ud_digit m i) (ud_secret keysG a i) (ud_secret keysR a i).

Context (hs : s < slh_chain_base.-1).

Lemma ud_ends_agree a m :
  key_agree a m ->
  ud_ends s.+1 YR keysR pp a m = ud_ends s YG keysG pp a m.
Proof.
move=> hka.
rewrite /ud_ends.
apply/eq_in_map => i hi.
rewrite mem_iota add0n in hi.
case/andP: hi => _ hi.
apply: ud_chain_node_agree; first exact: hka.
by right.
Qed.

Lemma ud_leaf_agree a m :
  key_agree a m ->
  ud_leaf s.+1 YR keysR pp a m = ud_leaf s YG keysG pp a m.
Proof.
move=> hka.
rewrite /ud_leaf.
rewrite (ud_ends_agree hka).
reflexivity.
Qed.

Lemma ud_wots_sign_agree a m :
  key_agree a m ->
  ud_wots_sign s.+1 YR keysR pp a m = ud_wots_sign s YG keysG pp a m.
Proof.
move=> hka.
apply: eq_from_tnth => i.
rewrite /ud_wots_sign !tnth_mktuple.
apply: ud_chain_node_agree; first exact: hka.
case hd: (ud_digit m i <= s); first by left.
right.
by rewrite ltnNge hd.
Qed.

Lemma ud_xnode_agree (msgf : nat -> bytes 16) l t h p :
  (forall q, key_agree (l, t, q)
    (msgf (addn (muln t (expn 2 slh_xmss_height)) q))) ->
  ud_xnode s.+1 YR keysR pp msgf l t h p =
  ud_xnode s YG keysG pp msgf l t h p.
Proof.
move=> hka.
elim: h p => [|h ih] p.
- exact: ud_leaf_agree (hka p).
- cbn [ud_xnode].
  by rewrite !ih.
Qed.

(** All keys agree at their honest messages. *)
Definition all_agree : Prop :=
  forall l t q, key_agree (l, t, q)
    (ud_msg s YG keysG pp l (addn (muln t (expn 2 slh_xmss_height)) q)).

Context (hfors : forall idx,
  ud_msg s.+1 YR keysR pp 0 idx = ud_msg s YG keysG pp 0 idx).

Lemma ud_msg_agree : all_agree ->
  forall l idx, ud_msg s.+1 YR keysR pp l idx = ud_msg s YG keysG pp l idx.
Proof.
move=> hag.
elim=> [|l ih] idx.
- exact: hfors.
- change (ud_xnode s.+1 YR keysR pp (ud_msg s.+1 YR keysR pp l) l idx slh_xmss_height 0 =
    ud_xnode s YG keysG pp (ud_msg s YG keysG pp l) l idx slh_xmss_height 0).
  have e : ud_msg s.+1 YR keysR pp l = ud_msg s YG keysG pp l
    by apply: boolp.funext => x; exact: ih.
  rewrite e.
  apply: ud_xnode_agree => q.
  exact: hag.
Qed.

Lemma ud_auth_agree l t q :
  all_agree ->
  ud_auth s.+1 YR keysR pp l t q = ud_auth s YG keysG pp l t q.
Proof.
move=> hag.
rewrite /ud_auth.
have e : ud_msg s.+1 YR keysR pp l = ud_msg s YG keysG pp l
  by apply: boolp.funext => x; exact: (ud_msg_agree hag l x).
rewrite e.
apply: eq_map => j.
apply: ud_xnode_agree => q'.
exact: hag.
Qed.

Lemma ud_xmss_sign_agree a m :
  all_agree ->
  key_agree a m ->
  ud_xmss_sign s.+1 YR keysR pp a m = ud_xmss_sign s YG keysG pp a m.
Proof.
move=> hag hka.
rewrite /ud_xmss_sign (ud_wots_sign_agree hka).
congr pair.
apply: val_inj.
exact: ud_auth_agree.
Qed.

Lemma ud_layers_sign_succ s0 Y0 keys0 pp0 c layer index m :
  ud_layers_sign s0 Y0 keys0 pp0 c.+1 layer index m =
  ud_xmss_sign s0 Y0 keys0 pp0 (shrincs_slh_layer_coord layer index) m ::
  ud_layers_sign s0 Y0 keys0 pp0 c layer.+1 (index %/ 2 ^ slh_xmss_height)
    (shrincs_slh_xmss_recover shrincs_slh_table pp0
      (shrincs_slh_layer_coord layer index) m
      (ud_xmss_sign s0 Y0 keys0 pp0 (shrincs_slh_layer_coord layer index) m)).
Proof. reflexivity. Qed.

Lemma ud_layers_sign_agree count layer index m :
  all_agree ->
  m = ud_msg s YG keysG pp layer index ->
  ud_layers_sign s.+1 YR keysR pp count layer index m =
  ud_layers_sign s YG keysG pp count layer index m.
Proof.
move=> hag.
elim: count layer index m => [|c ih] layer index m hm.
- reflexivity.
- rewrite !ud_layers_sign_succ.
  set e := expn 2 slh_xmss_height.
  have hq : index %% e < e by rewrite ltn_pmod // expn_gt0.
  have hdiv : addn (muln (index %/ e) e) (index %% e) = index
    := esym (divn_eq index e).
  have hm' : m = ud_msg s YG keysG pp layer
      (addn (muln (index %/ e) e) (index %% e)) by rewrite hdiv.
  have hka : key_agree (layer, index %/ e, index %% e) m.
  { have := hag layer (index %/ e) (index %% e).
    by rewrite hdiv -hm. }
  have hrec := ud_xmss_recover (s:=s) (Y:=YG) (keys:=keysG) (pp:=pp)
    hq hm'.
  have hsg : ud_xmss_sign s.+1 YR keysR pp
      (shrincs_slh_layer_coord layer index) m =
    ud_xmss_sign s YG keysG pp (shrincs_slh_layer_coord layer index) m
    := ud_xmss_sign_agree hag hka.
  rewrite hsg.
  refine (f_equal (cons _) _).
  have hsign : shrincs_slh_layer_coord layer index = (layer, index %/ e, index %% e)
    by reflexivity.
  rewrite hsign.
  rewrite hrec.
  apply: ih.
  reflexivity.
Qed.

End Agree.
