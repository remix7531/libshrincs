(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.path_policy

    The literal automatic signer chooses the stateless path exactly when
    no stateful leaf is available. Grinding failure on an available leaf
    remains a failure. The path-selecting ROM callbacks retain this policy
    while replacing only H_msg_sf by the game's supplied digest. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec schemes.
From Shrincs.internal.ssprove.fxmss Require Import bridge.model.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Lemma shrincs_sign_automatic (message ctx : seq UInt8) (sk : Bytes 82)
    (state_ctr : option UInt64) (opt_rand : option (Bytes 16)) :
  shrincs_sign message ctx sk state_ctr opt_rand =
  shrincs_sign_path message ctx sk state_ctr
    (~~ isSome (shrincs_sf_leaf_select (slice sk 64 2) state_ctr)) opt_rand.
Proof.
rewrite /shrincs_sign_path /shrincs_sign /shrincs_sf_sign.
case: (shrincs_sf_leaf_select (slice sk 64 2) state_ctr) => [[i h]|]; reflexivity.
Qed.

(** Restoring the concrete digest in the ROM adapter gives the literal
    selected-path signer, including failure and both randomizer modes. *)
Lemma shrincs_sign_finish_concrete (sk : shrincs_secret)
    (cm : shrincs_message) stateless opt_rand :
  fxmss_sf_message_valid cm ->
  shrincs_sign_path cm.2 cm.1 sk.1 sk.2 stateless opt_rand =
  shrincs_sign_finish (sk, (cm, (stateless, opt_rand)))
    (if stateless then None
     else omap shrincs_fxmss_rom_hash_eval (fxmss_sf_sign_query sk cm)).
Proof.
move=> hm.
case: stateless; first reflexivity.
rewrite /shrincs_sign_path shrincs_fxmss_rom_sign_bridge hm.
change ((if fxmss_sf_sign_query sk cm is Some x then
  shrincs_sf_sign_with_digest cm.2 cm.1 sk.1 sk.2 (shrincs_fxmss_rom_hash_eval x)
  else None) =
  shrincs_sign_finish (sk, (cm, (false, opt_rand)))
    (omap shrincs_fxmss_rom_hash_eval (fxmss_sf_sign_query sk cm))).
case: (fxmss_sf_sign_query sk cm) => [x|]; reflexivity.
Qed.
