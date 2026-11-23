(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 * Copyright (c) 2026 remix7531 <remix7531@mailbox.org>
 *)

(** * The shared half of the specification vector check

    test/spec/kat_to_v.awk turns reference vectors into files stating
    [actual == expected] over the helpers below. The functions under test
    are Shrincs.spec's own, evaluated by the kernel's virtual machine.
    A full stateless check can reuse the matching raw-verifier proof. *)

From Stdlib Require Import BinInt.
From mathcomp Require Import boot algebra.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs Require Import spec.

(* A byte string of the vector file, as the fixed-length and the free-length type. *)
Definition free (bytes : seq nat) : seq (word U8) := [seq uint U8 b | b <- bytes].
Definition fixed (n : nat) (bytes : seq nat) : n.-tuple (word U8) := slice (free bytes) 0 n.

(* Results, back as the numbers the vector file prints. *)
Definition bytes_of (x : seq (word U8)) : seq nat := [seq Z.to_nat (wunsigned b) | b <- x].
Definition optional_bytes_of {n : nat} (x : option (n.-tuple (word U8))) : option (seq nat) :=
  omap (fun y : n.-tuple (word U8) => bytes_of y) x.
Definition keypair_bytes_of (p : Bytes 82 * Bytes 48) : seq nat * seq nat :=
  (bytes_of p.1, bytes_of p.2).
Definition grinded_of (r : word U16 * seq nat) : nat * seq nat := (Z.to_nat (wunsigned r.1), r.2).

(* [sha256] is locked, so the hash calls are exposed and unlocked before
   the virtual machine runs. The cast is checked once, at [Qed]. Signer
   refusal cases return before hashing. Delta reduction preserves let-bound
   sharing until evaluation instead of substituting large signatures eagerly. *)
Ltac run :=
  cbv delta [shrincs_verify shrincs_keygen shrincs_sign slh_dsa_verify slh_dsa_sign
    slh_dsa_digest_message hypertree_verify hypertree_sign
    xmss_sign xmss_pubkey_from_sig xmss_node xmss_node_at
    fors_sign fors_pubkey_from_sig fors_node fors_node_at fors_sk_gen
    wots_tw_pubkey_gen wots_tw_sign wots_tw_pubkey_from_sig wots_tw_chain_iter
    fxmss_sign fxmss_node fxmss_node_at
    H_msg_sl PRF_msg_sl PRF_msg_sf hmac_sha256 hmac_sha256_total T_sl T_k
    shrincs_sf_verify shrincs_sf_parse fxmss_pubkey_from_sig H_msg_sf H
    wots_c_pubkey_from_sig wots_c_sign wots_c_pubkey_gen wots_c_map_digest
    wots_c_grind_to_constant_sum wots_c_chain_iter PRF H_grind F T_sf];
  rewrite ?sha256.unlock;
  vm_cast_no_check (erefl true).

(* Reuse the raw verifier's kernel result when its complete input agrees. *)
Lemma stateless_verify (message signature ctx : seq UInt8) (pubkey : Bytes 48) :
  shrincs_sf_message_domain message ctx ->
  shrincs_verify message (uint U8 255 :: signature) ctx pubkey =
  slh_dsa_verify (slice pubkey 32 16 ++ message) signature ctx
    (slice pubkey 0 16) (slice pubkey 16 16).
Proof. by move=> h; rewrite /shrincs_verify h eqxx. Qed.

Ltac run_stateless expected :=
  lazymatch goal with
  | |- context[shrincs_verify ?message ?signature ?ctx ?pubkey] =>
      let hdomain := fresh "hdomain" in
      assert (hdomain : shrincs_sf_message_domain message ctx) by
        vm_cast_no_check (erefl true);
      rewrite (@stateless_verify message _ ctx pubkey hdomain)
  end;
  (* Sliced and literal tuples have different size proofs. Check their values
     before reusing the result, so conversion never unfolds the verifier. *)
  let statement := type of expected in
  lazymatch statement with
  | context[slh_dsa_verify ?m' ?s' ?c' ?p' ?r'] =>
      lazymatch goal with
      | |- context[slh_dsa_verify ?m ?s ?c ?p ?r] =>
          let hargs := fresh "hargs" in
          assert (hargs : slh_dsa_verify m s c p r = slh_dsa_verify m' s' c' p' r') by
            (f_equal; apply/eqP; vm_cast_no_check (erefl true));
          rewrite hargs;
          exact expected
      end
  end.
