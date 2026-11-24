(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.literal_sign

    Both paths preserve the literal signatures and stateful consumption when
    the shared table contains the real PRF outputs. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params shape games scheme instance
  prf.inputs bridge.model bridge.keygen bridge.sign bridge.oracles.
From Shrincs.internal.ssprove.slh Require Import params bridge.table bridge.endpoint.
From Shrincs.internal.ssprove.shrincs Require Import prf.literal_model
  prf.model prf.substitution prf.reduction prf.inputs.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt Lia.

#[local] Open Scope nat_scope.

Lemma shrincs_prf_stateless_signature_model pp sl sf tab R cm :
  shrincs_prf_stateless_signature pp sl sf tab R cm =
  int_to_bytes (uint U8 FXMSS_HEIGHT) 1 ++
    slh.games.slh_model_sign (shrincs_prf_stateless_keys pp tab)
      (pp,sl) (cm.1,sf ++ cm.2) R.
Proof.
rewrite /shrincs_prf_stateless_signature /slh.games.slh_model_sign
  /slh.games.slh_frame /shrincs_sf_bound_message.
reflexivity.
Qed.

Lemma shrincs_prf_stateless_randomizer_domain (r sf : bytes 16) cm :
  fxmss_sf_message_valid cm ->
  Z.leb (Z.of_nat (size (r ++ shrincs_sf_bound_message cm.2 cm.1 sf)))
    (Z.sub (Z.pow 2 61) 65).
Proof.
move=> hm.
have hb := shrincs_fxmss_rom_bound_message_valid cm sf hm.
move/Z.leb_le: hb => hb.
apply/Z.leb_le.
rewrite size_cat size_tuple Znat.Nat2Z.inj_add.
set n := Z.of_nat (size (shrincs_sf_bound_message cm.2 cm.1 sf)) in hb *.
set cap := (2 ^ 61)%Z in hb *.
lia.
Qed.

Lemma shrincs_prf_literal_stateless_sign st ks kp q cm random :
  fxmss_sf_message_valid cm ->
  shrincs_sign_path cm.2 cm.1 (shrincs_fxmss_rom_pack_secret st ks kp)
    (shrincs_fxmss_rom_counter st.2 q) true random =
  Some (shrincs_prf_stateless_signature st.1.1.1 st.1.1.2 st.1.2
    (shrincs_prf_real_table st.1.1.1 st.2.1 st.2.2 ks)
    (kh_eval shrincs_khf_prf_msg kp
      (shrincs_slh_prf_msg_input (if random is Some r then r else st.1.1.1)
        (shrincs_sf_bound_message cm.2 cm.1 st.1.2))) cm).
Proof.
move=> hm.
have [hks hkp hpp hsl [hsp hsf]] := shrincs_fxmss_rom_secret_slices st ks kp.
rewrite /shrincs_sign_path /shrincs_sign.
change (shrincs_sf_message_domain cm.2 cm.1) with (fxmss_sf_message_valid cm).
rewrite hm hks hkp hpp hsl hsf.
change (shrincs_sf_leaf_select _ None) with (@None (UInt64 * UInt8)).
cbn beta iota.
set r := if random is Some r then r else st.1.1.1.
set R := kh_eval shrincs_khf_prf_msg kp
  (shrincs_slh_prf_msg_input r (shrincs_sf_bound_message cm.2 cm.1 st.1.2)).
have hc : size cm.1 <= 255 := (andP hm).2.
have hr := shrincs_slh_prf_msg_eval_eq kp r
  (shrincs_sf_bound_message cm.2 cm.1 st.1.2)
  (shrincs_prf_stateless_randomizer_domain r st.1.2 cm hm).
have hs := @slh_model_sign_literal
  (shrincs_prf_stateless_keys st.1.1.1 (shrincs_prf_real_table st.1.1.1 st.2.1 st.2.2 ks))
  ks kp (st.1.1.1,st.1.1.2) (cm.1,st.1.2 ++ cm.2) random R hc
  (shrincs_prf_sign_keys_agree st.1.1.1 st.2.1 st.2.2 ks st.1.1.2
    (cm.1,st.1.2 ++ cm.2) R) hr.
rewrite hs slh_model_sign_slice shrincs_prf_stateless_signature_model.
reflexivity.
Qed.

Lemma shrincs_prf_literal_stateful_randomizer (st : shrincs_fxmss_state) kp a cm :
  fxmss_sf_message_valid cm ->
  shrincs_fxmss_prf_msg_eval shrincs_fxmss_sha256 kp st.1.1.1 a
    (shrincs_fxmss_bound_message (shrincs_fxmss_rom_embed_message st.1.1.2 cm)) =
  Some (kh_eval shrincs_khf_prf_msg kp
    (shrincs_fxmss_prf_msg_input st.1.1.1 a
      (shrincs_sf_bound_message cm.2 cm.1 st.1.1.2))).
Proof.
move=> hm.
rewrite shrincs_fxmss_rom_internal_bound_message.
apply: shrincs_fxmss_prf_msg_eval_eq.
exact: shrincs_fxmss_rom_bound_message_valid.
Qed.

Lemma shrincs_prf_literal_stateful_query st ks kp q cm :
  shrincs_fxmss_structure_legal st.2.1 st.2.2 ->
  fxmss_sf_message_valid cm ->
  fxmss_sf_sign_query
    (shrincs_fxmss_rom_pack_secret st ks kp, shrincs_fxmss_rom_counter st.2 q) cm =
  match shrincs_fxmss_select_leaf st.2.1 st.2.2 q with
  | None => None
  | Some a => Some
      (kh_eval shrincs_khf_prf_msg kp
        (shrincs_fxmss_prf_msg_input st.1.1.1 a
          (shrincs_sf_bound_message cm.2 cm.1 st.1.1.2)),
        ((st.1.1.1,st.1.2),
          ((Z.to_nat (wunsigned a.1), Z.to_nat (wunsigned a.2)),
            shrincs_sf_bound_message cm.2 cm.1 st.1.1.2)))
  end.
Proof.
move=> hl hm.
rewrite (shrincs_fxmss_rom_packed_sign_query st ks kp q cm hl).
case: shrincs_fxmss_select_leaf => [a|]; last reflexivity.
rewrite (shrincs_prf_literal_stateful_randomizer st kp a cm hm)
  shrincs_fxmss_rom_internal_bound_message.
reflexivity.
Qed.

Lemma shrincs_prf_literal_stateful_finish st ks kp q cm a md :
  shrincs_fxmss_structure_legal st.2.1 st.2.2 ->
  fxmss_sf_message_valid cm ->
  shrincs_fxmss_select_leaf st.2.1 st.2.2 q = Some a ->
  shrincs_sf_sign_with_digest cm.2 cm.1 (shrincs_fxmss_rom_pack_secret st ks kp)
    (shrincs_fxmss_rom_counter st.2 q) md =
  shrincs_prf_stateful_signature st.1.1.1 st.2.1 st.2.2
    (shrincs_prf_real_table st.1.1.1 st.2.1 st.2.2 ks) a
    (kh_eval shrincs_khf_prf_msg kp
      (shrincs_fxmss_prf_msg_input st.1.1.1 a
        (shrincs_sf_bound_message cm.2 cm.1 st.1.1.2))) md.
Proof.
move=> hl hm ha.
have hr := shrincs_prf_literal_stateful_randomizer st kp a cm hm.
have hf := shrincs_fxmss_rom_packed_sign_finish st ks kp q cm a _ md hl hm ha hr.
rewrite /shrincs_prf_stateful_signature
  (shrincs_prf_stateful_sign st.1.1.1 st.2.1 st.2.2 ks q a md ha).
exact hf.
Qed.

Lemma shrincs_prf_literal_stateless_finish st ks kp q cm random
    (secret : shrincs_secret) (tab : chMap (kh_M shrincs_khf_prf) (bytes 16)) :
  secret = (shrincs_fxmss_rom_pack_secret st ks kp,
    shrincs_fxmss_rom_counter st.2 q) ->
  tab = shrincs_prf_real_table st.1.1.1 st.2.1 st.2.2 ks ->
  fxmss_sf_message_valid cm ->
  shrincs_sign_path cm.2 cm.1 secret.1 secret.2 true random =
  Some (shrincs_prf_stateless_signature st.1.1.1 st.1.1.2 st.1.2 tab
    (kh_eval shrincs_khf_prf_msg kp
      (shrincs_slh_prf_msg_input (if random is Some r then r else st.1.1.1)
        (shrincs_sf_bound_message cm.2 cm.1 st.1.2))) cm).
Proof.
move=> hs ht hm.
rewrite hs ht.
exact: (shrincs_prf_literal_stateless_sign st ks kp q cm random hm).
Qed.
