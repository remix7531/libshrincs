(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.reduction

    The reduction of one UD leg to the static indistinguishability batch. It
    queries position [s] of every chain of every virtual key, reveals the
    public seed, installs the answers as the overrides at position [s+1] and
    completes the world locally. The query list does not depend on the
    digits, so the target class is the set of position-[s] chain tweaks.
    Each leg has the paper's cap [slh_wots_count * 35]. The ladder has one
    leg per position [0..14], followed by the final hop of [ud.final]. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.static_batch.
From Shrincs Require Import spec games schemes.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs.internal.ssprove.slh Require Import params model.address model.xmss
  model.fors model.hypertree model.signature bridge.model bridge.table games
  wots.classes wots.schedule ud.model ud.games ud.tables.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition ud_queries (s : nat) : seq (option tweak) :=
  [seq Some (slh_wots_hash_tweak ai.1 ai.2 s) | ai <- ud_chains].

(** The answers install the overrides at position [s+1]. *)
Definition ud_install (s : nat) (keys : shrincs_slh_secret_table)
    (ys : seq (bytes 16)) : shrincs_slh_secret_table :=
  keys_stack (ud_block s.+1) ys keys.

Definition slh_ud_red_gen (s : nat) : raw_code slh_public_key :=
  st ← get slh_state_loc ;;
  #assert ~~ isSome st ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  out ← call [ batch_gen ] : { 'unit ~> batch_output shrincs_thf } tt ;;
  keys ← slh_sample_keys (slh_secret_schedule ++ slh_ud_schedule s) ;;
  let keys' := ud_install s keys out.2 in
  let pk := (out.1, ud_root s.+1 (ud_lookup keys') keys' out.1) in
  #put slh_state_loc := Some (keys', pk) ;;
  ret pk.

Definition R_slh_ud (hedged : bool) (q_s : nat) (s : nat) (V : slh_view_filter) :
    package (I_batch_ud shrincs_thf) slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_ud_red_gen s };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_ud_sign_body s.+1 hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_ud_check s.+1 V c }
].
ssprove_valid.
all: unfold slh_ud_red_gen, slh_ud_sign_body, slh_ud_sign_rest, slh_ud_check,
  slh_ud_check_rest, slh_randomizer.
all: ssprove_valid.
exact: slh_sample_keys_valid.
Defined.
