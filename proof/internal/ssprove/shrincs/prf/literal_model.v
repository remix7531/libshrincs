(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.literal_model

    The shared schedule contains every stateless secret read of generation
    and signing. Its real table therefore agrees with literal derivation. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.model prf.substitution
  prf.reduction.
From Shrincs.internal.ssprove.slh Require Import params instance model.address
  model.wots model.fors model.hypertree bridge.table bridge.endpoint bridge.model.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

#[local] Open Scope nat_scope.

Lemma shrincs_prf_wots_address_mem l t k j :
  l < 5 -> t < 2 ^ (9 * (4 - l)) -> k < 2 ^ 9 -> j < 35 ->
  shrincs_slh_wots_prf_address (l,t,k) j \in shrincs_slh_secret_schedule.
Proof.
move=> hl ht hk hj.
rewrite /shrincs_slh_secret_schedule /shrincs_slh_table_addresses mem_cat.
apply/orP; left. apply/flatten_mapP.
exists (l, 2 ^ (9 * (4-l))).
- case: l hl ht => [|l] hl ht.
  + have hn : 9 * (4-0) = 36 by [].
    rewrite hn. exact: mem_head.
  + case: l hl ht => [|l] hl ht.
    * have hn : 9 * (4-1) = 27 by [].
      rewrite hn. apply: mem_behead. exact: mem_head.
    * case: l hl ht => [|l] hl ht.
      { have hn : 9 * (4-2) = 18 by [].
        rewrite hn. do 2 apply: mem_behead. exact: mem_head. }
      case: l hl ht => [|l] hl ht.
      { have hn : 9 * (4-3) = 9 by [].
        rewrite hn. do 3 apply: mem_behead. exact: mem_head. }
      case: l hl ht => [|l] hl ht.
      { have hn : 9 * (4-4) = 0 by [].
        rewrite hn. do 4 apply: mem_behead. exact: mem_head. }
      by move: hl; rewrite !ltnS ltn0.
- exact: shrincs_slh_prf_addresses_mem ht hk hj.
Qed.

Lemma shrincs_prf_fors_address_mem t k j :
  t < 2 ^ 36 -> k < 2 ^ 9 -> j < 10 * 2 ^ 13 ->
  shrincs_slh_fors_prf_address (0,t,k) j \in shrincs_slh_secret_schedule.
Proof.
move=> ht hk hj.
rewrite /shrincs_slh_secret_schedule /shrincs_slh_table_addresses mem_cat.
apply/orP; right.
exact: (@shrincs_slh_prf_addresses_mem true 0 (2 ^ 36) (2 ^ 9)
  (10 * 2 ^ 13) t k j ht hk hj).
Qed.

Lemma shrincs_prf_wots_key_agrees pp b d sk l t k j :
  l < 5 -> t < 2 ^ (9 * (4 - l)) -> k < 2 ^ 9 -> j < 35 ->
  slh_key_agrees
    (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp b d sk)) pp sk
    (shrincs_slh_wots_prf_address (l,t,k) j).
Proof.
move=> hl ht hk hj.
have ha := shrincs_prf_wots_address_mem l t k j hl ht hk hj.
rewrite /slh_key_agrees /shrincs_prf_stateless_keys /shrincs_prf_real_table.
rewrite (@shrincs_slh_reindex_real_lookup pp sk (schedule.shrincs_prf_schedule pp b d)
  shrincs_slh_secret_schedule _ ha (@shrincs_prf_schedule_stateless_mem pp b d _ ha)).
reflexivity.
Qed.

Lemma shrincs_prf_fors_key_agrees pp b d sk t k j :
  t < 2 ^ 36 -> k < 2 ^ 9 -> j < 10 * 2 ^ 13 ->
  slh_key_agrees
    (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp b d sk)) pp sk
    (shrincs_slh_fors_prf_address (0,t,k) j).
Proof.
move=> ht hk hj.
have ha := shrincs_prf_fors_address_mem t k j ht hk hj.
rewrite /slh_key_agrees /shrincs_prf_stateless_keys /shrincs_prf_real_table.
rewrite (@shrincs_slh_reindex_real_lookup pp sk (schedule.shrincs_prf_schedule pp b d)
  shrincs_slh_secret_schedule _ ha (@shrincs_prf_schedule_stateless_mem pp b d _ ha)).
reflexivity.
Qed.

Lemma shrincs_prf_node_reads (reads : nat -> Prop) cap height index :
  (forall j, j < cap -> reads j) ->
  index.+1 * 2 ^ height <= cap -> slh_node_keys_agree reads height index.
Proof.
move=> he.
elim: height index => [|height ih] index hb.
- apply: he.
  by move: hb; rewrite expn0 muln1.
- have hr : index.*2.+2 * 2 ^ height <= cap.
  { by rewrite -doubleS -muln2 -mulnA -expnS. }
  have hl : index.*2.+1 * 2 ^ height <= cap.
  { exact: leq_trans (leq_mul (leqnSn _) (leqnn _)) hr. }
  split; [exact: ih hl | exact: ih hr].
Qed.

Lemma shrincs_prf_auth_reads (reads : nat -> Prop) cap height index :
  (forall j, j < cap * 2 ^ height -> reads j) ->
  index < cap * 2 ^ height -> slh_auth_keys_agree reads height index.
Proof.
move=> he hi j.
apply: shrincs_prf_node_reads he _.
exact: substitution.shrincs_prf_auth_node_bound (ltn_ord j) hi.
Qed.

Lemma shrincs_prf_wots_keys_agree pp b d sk l t k :
  l < 5 -> t < 2 ^ (9 * (4 - l)) -> k < 2 ^ 9 ->
  slh_wots_keys_agree
    (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp b d sk)) pp sk (l,t,k).
Proof.
move=> hl ht hk j.
exact: shrincs_prf_wots_key_agrees hl ht hk (ltn_ord j).
Qed.

Lemma shrincs_prf_xmss_keys_agree pp b d sk l t k :
  l < 5 -> t < 2 ^ (9 * (4 - l)) -> k < 2 ^ 9 ->
  slh_xmss_keys_agree
    (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp b d sk)) pp sk (l,t,k).
Proof.
move=> hl ht hk.
split; first exact: shrincs_prf_wots_keys_agree hl ht hk.
apply: (@shrincs_prf_auth_reads _ 1).
- rewrite mul1n => j hj.
  exact: shrincs_prf_wots_keys_agree hl ht hj.
- by rewrite mul1n.
Qed.

Lemma shrincs_prf_fors_keys_agree pp b d sk t k indices :
  t < 2 ^ 36 -> k < 2 ^ 9 ->
  slh_fors_keys_agree
    (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp b d sk)) pp sk
    (0,t,k) indices.
Proof.
move=> ht hk i.
have hi := shrincs_prf_fors_index_bound indices i.
split; first exact: shrincs_prf_fors_key_agrees ht hk hi.
apply: (@shrincs_prf_auth_reads _ slh_fors_count) hi.
move=> j hj.
exact: shrincs_prf_fors_key_agrees ht hk hj.
Qed.

Lemma shrincs_prf_layers_keys_agree pp b d sk count layer index :
  count + layer <= 5 -> index < 2 ^ (9 * (5 - layer)) ->
  slh_layers_keys_agree
    (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp b d sk)) pp sk
    count layer index.
Proof.
elim: count layer index => [|count ih] layer index hc hi; first exact I.
rewrite addSn -addnS in hc.
have hl : layer < 5 := leq_trans (leq_addl count layer.+1) hc.
have he : 5 - layer = (4 - layer).+1 by rewrite subSn //; exact: ltnW hl.
have ht : index %/ 2 ^ 9 < 2 ^ (9 * (4 - layer)).
{ by rewrite ltn_divLR ?expn_gt0 // -expnD addnC -mulnS -he. }
split.
- apply: shrincs_prf_xmss_keys_agree hl ht _.
  exact: ltn_pmod (expn_gt0 2 9).
- apply: ih hc _.
  by rewrite subnS he.
Qed.

Lemma shrincs_prf_root_keys_agree pp b d sk :
  slh_node_keys_agree
    (fun i => slh_wots_keys_agree
      (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp b d sk)) pp sk (4,0,i))
    slh_xmss_height 0.
Proof.
apply: (@shrincs_prf_node_reads _ (2 ^ 9)).
- move=> j hj.
  apply: shrincs_prf_wots_keys_agree hj; by [].
- by rewrite mul1n.
Qed.

Lemma shrincs_prf_digest_index_bound tree leaf :
  tree < 2 ^ 36 -> leaf < 2 ^ 9 ->
  tree * 2 ^ 9 + leaf < 2 ^ (9 * (5 - 0)).
Proof.
move=> ht hl.
have he : 9 * (5 - 0) = 36 + 9 by [].
rewrite he expnD.
apply: leq_trans (_ : tree.+1 * 2 ^ 9 <= _).
- by rewrite mulSn [2 ^ 9 + _]addnC ltn_add2l.
- exact: leq_mul ht (leqnn _).
Qed.

Lemma shrincs_prf_sign_keys_agree pp b d sk root cm random :
  slh_sign_keys_agree
    (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp b d sk))
    (pp,root) sk cm random.
Proof.
rewrite /slh_sign_keys_agree.
case hdig: slh_dsa_digest_message => [[md tree] leaf].
have hd := slh.bridge.digest.shrincs_slh_spec_digest_range random pp root
  (slh.games.slh_frame cm).
change (let: (_, t, l) := slh_dsa_digest_message random pp root (slh.games.slh_frame cm)
  in (0 <= wunsigned t < 2^36)%Z /\ (0 <= wunsigned l < 2^9)%Z) in hd.
rewrite hdig in hd.
have bound (x : Z) n : (0 <= x < 2 ^ Z.of_nat n)%Z -> Z.to_nat x < 2 ^ n.
{ move=> [hx hb].
  apply/ltP.
  apply Znat.Nat2Z.inj_lt.
  by rewrite Znat.Z2Nat.id // shape.Z_of_nat_expn2. }
have ht := bound _ 36 hd.1.
have hl := bound _ 9 hd.2.
split.
- exact: shrincs_prf_fors_keys_agree ht hl.
- apply: shrincs_prf_layers_keys_agree.
  + by [].
  + exact: shrincs_prf_digest_index_bound ht hl.
Qed.

Lemma shrincs_prf_stateless_root_real pp b d sk :
  xmss_node sk (uint U32 0) (uint U32 slh_xmss_height) pp (uint U8 4) (uint U64 0) =
  Some (slh.games.slh_model_root pp
    (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp b d sk))).
Proof.
apply: slh_model_root_agree.
exact: shrincs_prf_root_keys_agree.
Qed.

Lemma shrincs_prf_stateless_sign_real pp b d sk sk_prf root cm random R :
  size cm.1 <= 255 ->
  PRF_msg_sl sk_prf (if random is Some r then r else pp)
    (slh.games.slh_frame cm) = Some R ->
  omap (fun signature : Bytes SPHX_SIGNATURE_SIZE => tval signature)
    (slh_dsa_sign cm.2 cm.1 sk sk_prf pp root random) =
  Some (slh.games.slh_model_sign
    (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp b d sk))
    (pp,root) cm R).
Proof.
move=> hc hr.
apply: (@slh_model_sign_literal_bytes _ sk sk_prf (pp,root) cm random R) hc _ hr.
exact: shrincs_prf_sign_keys_agree.
Qed.
