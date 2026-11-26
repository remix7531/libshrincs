(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_sample

    The byte sampler of the endpoint and the node sampler of the OpenPRE
    game have the same distribution, hence so do their sequence samplers. The
    key sampling of the endpoint splits into the WOTS block and the FORS
    block. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.open_pre
  games.uniform_seq toolkit.sample_seq toolkit.byte_sampling
  toolkit.sampler_eq.
From Shrincs.internal.ssprove.slh Require Import params bridge.table games
  fors.sim_keys.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.
From Shrincs Require Import spec games schemes.
From mathcomp Require Import reals distr.

Import PackageNotation.
#[local] Open Scope package_scope.

Lemma Pr_fst_dBytes_node :
  Pr_fst (dBytes 16 : raw_code (bytes 16)) = Pr_fst open_pre.node_sampler.
Proof.
apply: distr_ext => x.
rewrite Pr_fst_node_sampler open_pre.uniform_finite_point.
have hp := sample_tuple_byte_uniform dByte byte_sampler_uniform sample_bytes erefl
  (fun _ => erefl) 16 x.
have hc : #|dspr.finite_node| = (256 ^ 16)%nat := card_bytes 16.
rewrite hc.
exact: hp.
Qed.

Lemma Pr_fst_seq_dBytes_node n :
  Pr_fst (sample_seq (dBytes 16) n) =
  Pr_fst (sample_seq open_pre.node_sampler n).
Proof.
elim: n => [|n ih] //.
rewrite !sample_seq_succ_distribution ih.
by rewrite Pr_fst_dBytes_node.
Qed.

(** Sampling a concatenated schedule is sampling the blocks in turn. *)
Lemma slh_sample_keys_cat l1 l2 :
  slh_sample_keys (l1 ++ l2) =
  (k1 ← sample_seq (dBytes 16) (size l1) ;;
   k2 ← sample_seq (dBytes 16) (size l2) ;;
   ret (slh_fill (l1 ++ l2) (k1 ++ k2))).
Proof.
rewrite slh_sample_keys_fill size_cat sample_seq_cat !bind_assoc.
congr (bind _ _).
apply: boolp.funext => k1.
by rewrite !bind_assoc.
Qed.

Local Opaque slh_wots_sched slh_fors_sched.

(** The keys of the endpoint are the filled table of the two blocks. *)
Lemma slh_sample_keys_split :
  slh_sample_keys (slh_wots_sched ++ slh_fors_sched) =
  (kW ← sample_seq (dBytes 16) (size slh_wots_sched) ;;
   xs ← sample_seq (dBytes 16) (size slh_fors_sched) ;;
   ret (slh_keys kW xs)).
Proof.
exact: slh_sample_keys_cat.
Qed.
