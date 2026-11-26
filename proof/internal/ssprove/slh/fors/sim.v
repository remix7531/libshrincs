(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim

    The simulator of the ideal stateless endpoint on top of the static
    OpenPRE game of the FORS leaf secrets. Key generation commits all FORS
    leaf secrets to the game, reveals the public seed and samples the WOTS
    secrets itself. Signing replays the bookkeeping of the cover game, opens
    the ten leaves a signature reveals and signs from the WOTS table, the
    committed leaf images and the opened secrets. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  games.open_pre.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params games bridge.table
  fors.coverage fors.cover fors.sim_keys fors.sim_data fors.sim_sign.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_wots_sched slh_fors_sched slh_fors_ts slh_secret_schedule.

Abbreviation sim_T := shrincs_thf.

Definition sim_p : nat := slh_fors_secret_count.

(** The OpenPRE game of the FORS leaf secrets. *)
Definition fors_open_pre (b : bool) :=
  open_pre.G_open_pre sim_T shrincs_fors_dspr_encode slh_fors_leaf_class
    sim_p slh_fors_ts b.

Definition sim_state_loc := mkloc 3700
  (None : option (seq (bytes 16) * (seq (bytes 16) * slh_public_key))).

Definition sim_locations : Locations :=
  [fmap sim_state_loc; slh_log_loc; slh_count_loc; slh_done_loc;
    slh_randomizers_loc; slh_itsr_log_loc; itsr.itsr_count_loc;
    itsr.itsr_done_loc].

Definition sim_oquery_sig :=
  mkopsig open_pre.OQUERY 'unit ('list (th_N sim_T)).
Definition sim_oreveal_sig :=
  mkopsig open_pre.OREVEAL 'unit (th_PP sim_T).
Definition sim_oopen_sig :=
  mkopsig open_pre.OOPEN 'nat dspr.node.

Definition sim_gen_tail (ys : seq (bytes 16)) (pp : bytes 16) :
    raw_code slh_public_key :=
  kW ← sample_seq (dBytes 16) (size slh_wots_sched) ;;
  #put sim_state_loc :=
    Some (kW, (ys, (pp, slh_model_root pp (slh_fill slh_wots_sched kW)))) ;;
  ret (pp, slh_model_root pp (slh_fill slh_wots_sched kW)).

Definition sim_gen_body : raw_code slh_public_key :=
  st ← get sim_state_loc ;;
  #assert ~~ isSome st ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  ys ← opr sim_oquery_sig tt (fun y => ret y) ;;
  pp ← opr sim_oreveal_sig tt (fun y => ret y) ;;
  sim_gen_tail ys pp.

(** Opening a list of slots, in order. *)
Fixpoint sim_open (slots : seq nat) : raw_code (chList dspr.node) :=
  match slots with
  | [::] => ret [::]
  | s :: rest =>
      x ← opr sim_oopen_sig s (fun x => ret x) ;;
      xs ← sim_open rest ;;
      ret (x :: xs)
  end.

Definition sim_sign_body (hedged : bool) (q_s : nat) (cm : slh_message) :
    raw_code ('option slh_signature) :=
  st ← getSome sim_state_loc ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  count ← get slh_count_loc ;;
  #assert (count < q_s) ;;
  #put slh_count_loc := count.+1 ;;
  log ← get slh_log_loc ;;
  #put slh_log_loc := cm :: log ;;
  if slh_message_valid cm then
    random ← (if hedged then (dBytes 16 : raw_code (bytes 16))
      else ret st.2.2.1) ;;
    table ← get slh_randomizers_loc ;;
    R ← (if getm table (false, random ++ slh_frame cm) is Some R then ret R
      else
        R ← slh_cover_fresh q_s st.2.2 cm ;;
        #put slh_randomizers_loc :=
          setm table (false, random ++ slh_frame cm) R ;;
        ret R) ;;
    secrets ← sim_open (slh_sign_slots R st.2.2 cm) ;;
    ret (Some (slh_sim_sign (slh_fill slh_wots_sched st.1)
      (slh_sim_leaf st.2.2.1 st.2.1) secrets
      st.2.2 cm R))
  else ret None.

Lemma sim_open_valid (L : Locations) (I : Interface) slots :
  fhas I (open_pre.OOPEN, ('nat, dspr.node)) ->
  ValidCode L I (sim_open slots).
Proof.
move=> hI.
elim: slots => [|s rest ih] /=.
- exact: valid_ret.
- ssprove_valid.
Qed.

Definition slh_sim (hedged : bool) (q_s : nat) :
    package (open_pre.I_prefix sim_T) slh_prefix.
Proof.
notypeclasses refine [package sim_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { sim_gen_body };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    sim_sign_body hedged q_s cm }
].
ssprove_valid.
all: unfold sim_gen_body, sim_gen_tail, sim_sign_body, slh_cover_fresh,
  sim_oquery_sig, sim_oreveal_sig.
all: ssprove_valid.
all: try (apply: sim_open_valid; rewrite /open_pre.I_prefix; fmap_solve).
exact: sample_seq_valid.
Defined.
