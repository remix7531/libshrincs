(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 * Copyright (c) 2026 remix7531 <remix7531@mailbox.org>
 *)

(** * Shrincs.games: security experiments

    The search experiments compare their success test with an always-false test. Their public seed is sampled lazily once and shared by every oracle of the experiment. Target selection closes when the seed is revealed. The PRF experiment keeps its key hidden. The KOTS experiment commits the message before generating a key and aborts if signing fails. *)

From mathcomp Require Export boot order algebra.
From HB Require Import structures.
From mathcomp Require Import word reals distr.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Export Utf8.
From extructures Require Export ord fset fmap.
From Equations Require Export Equations.
Require Equations.Prop.DepElim.
Set Equations With UIP.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".
Set Primitive Projections.

From SSProve.Crypt Require Export NominalPrelude TotalProbability HybridArgument.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(* Signing may refuse or return a signature and an updated secret key. SParam is chosen by the adversary before key generation. *)
Record sig_scheme := {
  Pk : choice_type ;
  Sk : choice_type ;
  Msg : choice_type ;
  Sig : choice_type ;
  SParam : choice_type ;
  keygen : SParam -> dist (Sk × Pk) ;
  sign : Sk -> Msg -> dist ('option (Sig × Sk)) ;
  verify : Pk -> Msg -> Sig -> bool
}.

(* The hash and its samplers are data. Each experiment below states the access it gives to them. *)
Record thf := {
  th_PP : choice_type ;
  th_T  : choice_type ;
  th_M  : choice_type ;
  th_N  : choice_type ;
  th_eval : th_PP -> th_T -> th_M -> th_N ;
  th_dPP : dist th_PP ;
  th_dM  : dist th_M ;
  th_dN  : dist th_N
}.

Record khf := {
  kh_K : choice_type ;
  kh_M : choice_type ;
  kh_N : choice_type ;
  kh_eval : kh_K -> kh_M -> kh_N ;
  kh_dK : dist kh_K ;
  kh_dN : dist kh_N
}.

(* Evaluation is available outside the static target class, under the same lazily sampled public seed. *)
Definition EVAL : nat := 43.

(* T is the challenged hash. Target selection is restricted by target_class and budget p. For collision and preimage games, b selects the real success test or an always-false test. *)
Module smtcr.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section SMTCRGame.
Context (T : thf) (target_class : th_T T -> bool) (p : nat).

Definition TQUERY : nat := 40.
Definition GETPP : nat := 41.
Definition CHECK : nat := 42.

Definition tcr_pp_loc := mkloc 44 (None : option (th_PP T)).
Definition tcr_tgts_loc :=
  mkloc 45 (emptym : {fmap nat → (th_T T × th_M T)}).
Definition tcr_tws_loc := mkloc 46 ([::] : seq (th_T T)).
Definition tcr_rev_loc := mkloc 47 (false : bool).

Definition I_SMTCR :=
  [interface
    [ TQUERY ] : { th_T T × th_M T ~> th_N T } ;
    [ GETPP ] : { 'unit ~> th_PP T } ;
    [ CHECK ] : { 'nat × th_M T ~> 'bool } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T }
  ].

(* Choose at most p target messages at distinct tweaks before the seed is revealed. CHECK wins by supplying a different message with the same hash at one recorded tweak. *)
Definition SMTCR_game (b : bool) : game I_SMTCR :=
  [package [fmap tcr_pp_loc ; tcr_tgts_loc ; tcr_tws_loc ; tcr_rev_loc ] ;
    [ TQUERY ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert (target_class t) ;;
      revealed ← get tcr_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get tcr_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (t \notin tws) ;;
      tgts ← get tcr_tgts_loc ;;
      #put tcr_tgts_loc := setm tgts (size tws) (t, m) ;;
      #put tcr_tws_loc := rcons tws t ;;
      ppo ← get tcr_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcr_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    } ;
    [ GETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get tcr_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcr_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put tcr_rev_loc := true ;;
      ret pp
    } ;
    [ CHECK ] : { 'nat × th_M T ~> 'bool } '(j, m) {
      revealed ← get tcr_rev_loc ;;
      #assert revealed ;;
      if b then
        tgts ← get tcr_tgts_loc ;;
        match getm tgts j with
        | Some (t0, m0) =>
            ppo ← get tcr_pp_loc ;;
            pp ← match ppo with
                 | Some pp => ret pp
                 | None =>
                     pp ← th_dPP T ;;
                     #put tcr_pp_loc := Some pp ;;
                     ret pp
                 end ;;
            ret ((m != m0) && (th_eval T pp t0 m == th_eval T pp t0 m0))
        | None => ret false
        end
      else
        ret false
    } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      ppo ← get tcr_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcr_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    }
  ].

End SMTCRGame.
End smtcr.

Module smpre.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section SMPREGame.
Context (T : thf) (target_class : th_T T -> bool) (p : nat).

Definition PQUERY : nat := 50.
Definition PGETPP : nat := 51.
Definition PCHECK : nat := 52.

Definition pre_pp_loc := mkloc 54 (None : option (th_PP T)).
Definition pre_tgts_loc :=
  mkloc 55 (emptym : {fmap nat → (th_T T × th_M T)}).
Definition pre_tws_loc := mkloc 56 ([::] : seq (th_T T)).
Definition pre_rev_loc := mkloc 57 (false : bool).

Definition I_SMPRE :=
  [interface
    [ PQUERY ] : { th_T T ~> th_N T } ;
    [ PGETPP ] : { 'unit ~> th_PP T } ;
    [ PCHECK ] : { 'nat × th_M T ~> 'bool } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T }
  ].

(* At each chosen tweak, return the hash of a fresh hidden message. After seed revelation, CHECK accepts any preimage of a recorded output, including the original hidden message. *)
Definition SMPRE_game (b : bool) : game I_SMPRE :=
  [package [fmap pre_pp_loc ; pre_tgts_loc ; pre_tws_loc ; pre_rev_loc ] ;
    [ PQUERY ] : { th_T T ~> th_N T } (t) {
      #assert (target_class t) ;;
      revealed ← get pre_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get pre_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (t \notin tws) ;;
      x ← th_dM T ;;
      tgts ← get pre_tgts_loc ;;
      #put pre_tgts_loc := setm tgts (size tws) (t, x) ;;
      #put pre_tws_loc := rcons tws t ;;
      ppo ← get pre_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put pre_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t x)
    } ;
    [ PGETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get pre_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put pre_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put pre_rev_loc := true ;;
      ret pp
    } ;
    [ PCHECK ] : { 'nat × th_M T ~> 'bool } '(j, m) {
      revealed ← get pre_rev_loc ;;
      #assert revealed ;;
      if b then
        tgts ← get pre_tgts_loc ;;
        match getm tgts j with
        | Some (t0, x0) =>
            ppo ← get pre_pp_loc ;;
            pp ← match ppo with
                 | Some pp => ret pp
                 | None =>
                     pp ← th_dPP T ;;
                     #put pre_pp_loc := Some pp ;;
                     ret pp
                 end ;;
            ret (th_eval T pp t0 m == th_eval T pp t0 x0)%B
        | None => ret false
        end
      else
        ret false
    } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      ppo ← get pre_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put pre_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    }
  ].

End SMPREGame.
End smpre.

Module smud.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section SMUDGame.
Context (T : thf) (target_class : th_T T -> bool) (p : nat).

Definition UQUERY : nat := 60.
Definition UGETPP : nat := 61.

Definition ud_pp_loc := mkloc 64 (None : option (th_PP T)).
Definition ud_tws_loc := mkloc 65 ([::] : seq (th_T T)).
Definition ud_rev_loc := mkloc 66 (false : bool).

Definition I_SMUD :=
  [interface
    [ UQUERY ] : { th_T T ~> th_N T } ;
    [ UGETPP ] : { 'unit ~> th_PP T } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T }
  ].

(* Before seed revelation, answer distinct-tweak target queries with hashes of hidden random messages when b is true, or independent random outputs otherwise. Evaluation queries use the shared seed outside the target class. *)
Definition SMUD_game (b : bool) : game I_SMUD :=
  [package [fmap ud_pp_loc ; ud_tws_loc ; ud_rev_loc ] ;
    [ UQUERY ] : { th_T T ~> th_N T } (t) {
      #assert (target_class t) ;;
      revealed ← get ud_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get ud_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (t \notin tws) ;;
      (* Both game bits enforce the same query budget and distinctness. *)
      #put ud_tws_loc := rcons tws t ;;
      if b then
        ppo ← get ud_pp_loc ;;
        pp ← match ppo with
             | Some pp => ret pp
             | None =>
                 pp ← th_dPP T ;;
                 #put ud_pp_loc := Some pp ;;
                 ret pp
             end ;;
        x ← th_dM T ;;
        ret (th_eval T pp t x)
      else
        y ← th_dN T ;;
        ret y
    } ;
    [ UGETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get ud_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put ud_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put ud_rev_loc := true ;;
      ret pp
    } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      ppo ← get ud_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put ud_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    }
  ].

End SMUDGame.
End smud.

Module stcrp.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section STCRPGame.
Context (T : thf) (target_class : th_T T -> bool).
Context (Mb : choice_type) (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
        (prp : th_N T -> bool) (cap : nat) (p : nat).

Definition SQUERY : nat := 70.
Definition SGETPP : nat := 71.
Definition SCHECK : nat := 72.

Definition stcr_pp_loc := mkloc 74 (None : option (th_PP T)).
Definition stcr_tgts_loc :=
  mkloc 75 (emptym : {fmap nat → (th_T T × (Mb × 'nat))}).
Definition stcr_tws_loc := mkloc 76 ([::] : seq (th_T T)).
Definition stcr_rev_loc := mkloc 77 (false : bool).

Definition I_STCRP :=
  [interface
    [ SQUERY ] : { th_T T × Mb ~> th_N T × 'nat } ;
    [ SGETPP ] : { 'unit ~> th_PP T } ;
    [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool }
  ].

(* A target query searches counters below cap and returns the first encoded hash satisfying the target class and prp, aborting on exhaustion. After seed revelation, CHECK requires a collision from a different base message. Both encoded tweaks must lie in the target class. The candidate counter need not be bounded or first acceptable. There is no evaluation oracle. *)
Definition STCRP_game (b : bool) : game I_STCRP :=
  [package [fmap stcr_pp_loc ; stcr_tgts_loc ; stcr_tws_loc ; stcr_rev_loc ] ;
    [ SQUERY ] : { th_T T × Mb ~> th_N T × 'nat } '(t, m) {
      #assert (target_class t) ;;
      revealed ← get stcr_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get stcr_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (t \notin tws) ;;
      ppo ← get stcr_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put stcr_pp_loc := Some pp ;;
               ret pp
           end ;;
      let found := [seq i <- iota 0 cap |
        let q := enc t m i in
        if target_class q.1 then prp (th_eval T pp q.1 q.2) else false] in
      match found with
      | i :: _ =>
          tgts ← get stcr_tgts_loc ;;
          #put stcr_tgts_loc := setm tgts (size tws) (t, (m, i)) ;;
          #put stcr_tws_loc := rcons tws t ;;
          ret (th_eval T pp (enc t m i).1 (enc t m i).2, i)
      | [::] =>
          (* Counter search is bounded, so exhaustion aborts this query. *)
          #assert false ;;
          ret (th_eval T pp (enc t m 0).1 (enc t m 0).2, 0)
      end
    } ;
    [ SGETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get stcr_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put stcr_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put stcr_rev_loc := true ;;
      ret pp
    } ;
    [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } '(j, (m, ctr)) {
      revealed ← get stcr_rev_loc ;;
      #assert revealed ;;
      if b then
        tgts ← get stcr_tgts_loc ;;
        match getm tgts j with
        | Some (t0, (m0, i0)) =>
            ppo ← get stcr_pp_loc ;;
            pp ← match ppo with
                 | Some pp => ret pp
                 | None =>
                     pp ← th_dPP T ;;
                     #put stcr_pp_loc := Some pp ;;
                     ret pp
                 end ;;
            let target := enc t0 m0 i0 in
            let candidate := enc t0 m ctr in
            ret (if target_class target.1 && target_class candidate.1 then
                   (m != m0) &&
                   (th_eval T pp target.1 target.2 == th_eval T pp candidate.1 candidate.2)
                 else false)
        | None => ret false
        end
      else
        ret false
    }
  ].

End STCRPGame.
End stcrp.

Module prf.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section PRFGame.
Context (K : khf) (q : nat).

Definition FQUERY : nat := 80.

Definition prf_k_loc := mkloc 84 (None : option (kh_K K)).
Definition prf_qs_loc := mkloc 85 ([::] : seq (kh_M K)).

Definition I_PRF :=
  [interface
    [ FQUERY ] : { kh_M K ~> kh_N K }
  ].

(* Answer at most q distinct inputs using one hidden key when b is true, or independent random outputs otherwise. Unlike the tweakable-hash games, this game never reveals the key. *)
Definition PRF_game (b : bool) : game I_PRF :=
  [package [fmap prf_k_loc ; prf_qs_loc ] ;
    [ FQUERY ] : { kh_M K ~> kh_N K } (m) {
      ms ← get prf_qs_loc ;;
      #assert (size ms < q)%N ;;
      #assert (m \notin ms) ;;
      (* Distinct queries let the ideal branch sample without memoization. *)
      #put prf_qs_loc := rcons ms m ;;
      if b then
        ko ← get prf_k_loc ;;
        k ← match ko with
            | Some k => ret k
            | None =>
                k ← kh_dK K ;;
                #put prf_k_loc := Some k ;;
                ret k
            end ;;
        ret (kh_eval K k m)
      else
        y ← kh_dN K ;;
        ret y
    }
  ].

End PRFGame.
End prf.

Module kots.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section KOTSGame.
Context (S : sig_scheme).

Definition COMMIT : nat := 110.
Definition KFORGE : nat := 111.

Definition kots_pk_loc := mkloc 115 (None : option (Pk S)).
Definition kots_log_loc := mkloc 116 ([::] : seq (Msg S)).

Definition I_KOTS :=
  [interface
    [ COMMIT ] : { SParam S × Msg S ~> Pk S × 'option (Sig S) } ;
    [ KFORGE ] : { Msg S × Sig S ~> 'bool }
  ].

(* The adversary commits a message before key generation and receives its signature and public key only if signing succeeds. KFORGE accepts a valid signature on a different message when b is true, and always rejects otherwise. A failed commit aborts the experiment. *)
Definition KOTS_vc_game (b : bool) : game I_KOTS.
Proof.
  notypeclasses refine [package [fmap kots_pk_loc ; kots_log_loc ] ;
    [ COMMIT ] : { SParam S × Msg S ~> Pk S × 'option (Sig S) } '(sp, m) {
      pko ← get kots_pk_loc ;;
      #assert ~~ (isSome pko) ;;
      '(sk, pk) ← keygen S sp ;;
      r ← sign S sk m ;;
      match r with
      | Some (s, _) =>
          #put kots_pk_loc := Some pk ;;
          #put kots_log_loc := [:: m] ;;
          ret (pk, Some s)
      | None => @fail (Pk S × 'option (Sig S))
      end
    } ;
    [ KFORGE ] : { Msg S × Sig S ~> 'bool } '(m, s) {
      pk ← getSome kots_pk_loc ;;
      log ← get kots_log_loc ;;
      if b then
        ret (verify S pk m s && (m \notin log))
      else
        ret false
    }
  ].
  ssprove_valid.
  exact: valid_fail.
Defined.

End KOTSGame.
End kots.

Export smtcr smpre smud stcrp prf kots.

Definition tcr_budget (chain_count w : nat) : nat :=
  chain_count + chain_count * w.

Module stcrp_option.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section STCRPOptionGame.
Context (T : thf) (target_class : th_T T -> bool).
Context (Mb : choice_type) (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
        (prp : th_N T -> bool) (cap : nat) (p : nat).

Definition SQUERY : nat := 1000.
Definition SGETPP : nat := 1001.
Definition SCHECK : nat := 1002.

Definition stcr_option_pp_loc := mkloc 1000 (None : option (th_PP T)).
Definition stcr_option_tgts_loc :=
  mkloc 1001 (emptym : {fmap nat → (th_T T × (Mb × 'nat))}).
Definition stcr_option_tws_loc := mkloc 1002 ([::] : seq (th_T T)).
Definition stcr_option_rev_loc := mkloc 1003 (false : bool).

Definition I_STCRP_option :=
  [interface
    [ SQUERY ] : { th_T T × Mb ~> 'option (th_N T × 'nat) } ;
    [ SGETPP ] : { 'unit ~> th_PP T } ;
    [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T }
  ].

(* Every admitted query reserves its base tweak and consumes a slot, including
   search exhaustion, which returns None. Only successful slots are recorded.
   SCHECK requires revelation on both bits. Candidate counters are unrestricted.
   EVAL is available only outside the whole static target class. *)
Definition STCRP_option_game (b : bool) : game I_STCRP_option :=
  [package [fmap stcr_option_pp_loc ; stcr_option_tgts_loc ; stcr_option_tws_loc ; stcr_option_rev_loc ] ;
    [ SQUERY ] : { th_T T × Mb ~> 'option (th_N T × 'nat) } '(t, m) {
      #assert (target_class t) ;;
      revealed ← get stcr_option_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get stcr_option_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (t \notin tws) ;;
      #put stcr_option_tws_loc := rcons tws t ;;
      ppo ← get stcr_option_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put stcr_option_pp_loc := Some pp ;;
               ret pp
           end ;;
      let found := [seq i <- iota 0 cap |
        let q := enc t m i in
        if target_class q.1 then prp (th_eval T pp q.1 q.2) else false] in
      match found with
      | i :: _ =>
          tgts ← get stcr_option_tgts_loc ;;
          #put stcr_option_tgts_loc := setm tgts (size tws) (t, (m, i)) ;;
          ret (Some (th_eval T pp (enc t m i).1 (enc t m i).2, i))
      | [::] =>
          ret None
      end
    } ;
    [ SGETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get stcr_option_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put stcr_option_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put stcr_option_rev_loc := true ;;
      ret pp
    } ;
    [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } '(j, (m, ctr)) {
      revealed ← get stcr_option_rev_loc ;;
      #assert revealed ;;
      pp ← getSome stcr_option_pp_loc ;;
      if b then
        tgts ← get stcr_option_tgts_loc ;;
        match getm tgts j with
        | Some (t0, (m0, i0)) =>
            let target := enc t0 m0 i0 in
            let candidate := enc t0 m ctr in
            ret (if target_class target.1 && target_class candidate.1 then
                   (m != m0) &&
                   (th_eval T pp target.1 target.2 == th_eval T pp candidate.1 candidate.2)
                 else false)
        | None => ret false
        end
      else
        ret false
    } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      ppo ← get stcr_option_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put stcr_option_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    }
  ].

End STCRPOptionGame.
End stcrp_option.

Module tcrx.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section TCRXGame.
Context (T : thf) (target_class : th_T T -> bool)
        (partner : th_T T -> th_T T) (p : nat).

Definition XQUERY : nat := 1010.
Definition XGETPP : nat := 1011.
Definition XCHECK : nat := 1012.

Definition tcrx_pp_loc := mkloc 1010 (None : option (th_PP T)).
Definition tcrx_tgts_loc :=
  mkloc 1011 (emptym : {fmap nat → (th_T T × th_M T)}).
Definition tcrx_tws_loc := mkloc 1012 ([::] : seq (th_T T)).
Definition tcrx_rev_loc := mkloc 1013 (false : bool).

Definition I_TCRX :=
  [interface
    [ XQUERY ] : { th_T T × th_M T ~> th_N T } ;
    [ XGETPP ] : { 'unit ~> th_PP T } ;
    [ XCHECK ] : { 'nat × (th_T T × th_M T) ~> 'bool } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T }
  ].

(* Targets occupy distinct partner orbits in a static class. The intended
   partner is an involution preserving that class. After revelation, XCHECK
   accepts a different message at the target tweak or its partner with the
   same hash. EVAL is available only outside the whole static target class. *)
Definition TCRX_game (b : bool) : game I_TCRX :=
  [package [fmap tcrx_pp_loc ; tcrx_tgts_loc ; tcrx_tws_loc ; tcrx_rev_loc ] ;
    [ XQUERY ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert (target_class t) ;;
      revealed ← get tcrx_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get tcrx_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (t \notin tws) ;;
      #assert (partner t \notin tws) ;;
      tgts ← get tcrx_tgts_loc ;;
      #put tcrx_tgts_loc := setm tgts (size tws) (t, m) ;;
      #put tcrx_tws_loc := rcons tws t ;;
      ppo ← get tcrx_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcrx_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    } ;
    [ XGETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get tcrx_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcrx_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put tcrx_rev_loc := true ;;
      ret pp
    } ;
    [ XCHECK ] : { 'nat × (th_T T × th_M T) ~> 'bool } '(j, (t, m)) {
      revealed ← get tcrx_rev_loc ;;
      #assert revealed ;;
      pp ← getSome tcrx_pp_loc ;;
      if b then
        tgts ← get tcrx_tgts_loc ;;
        match getm tgts j with
        | Some (t0, m0) =>
            ret (target_class t && ((t == t0) || (t == partner t0)) &&
                 (m != m0) && (th_eval T pp t m == th_eval T pp t0 m0))
        | None => ret false
        end
      else
        ret false
    } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      ppo ← get tcrx_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcrx_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    }
  ].

End TCRXGame.
End tcrx.

Module stateful_rom.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(* Stateful ROM callbacks contain only data and pure computations. In
   particular, failure does not hide the successor, and neither signer nor
   verifier owns a second oracle table. Coherence is proved in the backend. *)
Record stateful_rom_scheme := {
  sf_Sk : choice_type;
  sf_Pk : choice_type;
  sf_Setup : choice_type;
  sf_Msg : choice_type;
  sf_Sig : choice_type;
  sf_Hin : choice_type;
  sf_Hout : choice_type;
  sf_setup_valid : sf_Setup -> bool;
  sf_message_valid : sf_Msg -> bool;
  sf_hash_valid : sf_Hin -> bool;
  sf_keygen : sf_Setup -> dist (sf_Sk × sf_Pk);
  sf_digest : dist sf_Hout;
  sf_sign_next : sf_Sk -> sf_Msg -> sf_Sk;
  sf_sign_query : sf_Sk -> sf_Msg -> option sf_Hin;
  sf_sign_finish : sf_Sk -> sf_Msg -> sf_Hout -> option sf_Sig;
  sf_verify_query : sf_Pk -> sf_Msg -> sf_Sig -> option sf_Hin;
  sf_verify_finish : sf_Pk -> sf_Msg -> sf_Sig -> sf_Hout -> bool
}.

Definition GEN : nat := 1400.
Definition SIGN : nat := 1401.
Definition HASH : nat := 1402.
Definition FORGE : nat := 1403.

Definition sf_scnt_loc := mkloc 1402 (0 : nat).
Definition sf_hcnt_loc := mkloc 1403 (0 : nat).
Definition sf_done_loc := mkloc 1404 false.

Section Experiment.
Context (S : stateful_rom_scheme).

Definition sf_st_loc := mkloc 1400 (None : option (sf_Sk S × sf_Pk S)).
Definition sf_log_loc := mkloc 1401 ([::] : seq (sf_Msg S)).
Definition sf_rom_loc :=
  mkloc 1405 (emptym : chMap (sf_Hin S) (sf_Hout S)).
Definition sf_locations : Locations :=
  [fmap sf_st_loc; sf_log_loc; sf_scnt_loc; sf_hcnt_loc;
    sf_done_loc; sf_rom_loc].

Definition I_EUCMA_prefix :=
  [interface
    [ GEN ] : { sf_Setup S ~> sf_Pk S };
    [ SIGN ] : { sf_Msg S ~> 'option (sf_Sig S) };
    [ HASH ] : { sf_Hin S ~> 'option (sf_Hout S) }
  ].

Definition I_EUCMA :=
  [interface
    [ GEN ] : { sf_Setup S ~> sf_Pk S };
    [ SIGN ] : { sf_Msg S ~> 'option (sf_Sig S) };
    [ HASH ] : { sf_Hin S ~> 'option (sf_Hout S) };
    [ FORGE ] : { sf_Msg S × sf_Sig S ~> 'bool }
  ].

Definition shared_lookup (x : sf_Hin S) : raw_code (sf_Hout S) :=
  table ← get sf_rom_loc ;;
  match getm table x with
  | Some md => ret md
  | None =>
      md ← sf_digest S ;;
      #put sf_rom_loc := setm table x md ;;
      ret md
  end.

Definition gen_body (sp : sf_Setup S) : raw_code (sf_Pk S) :=
  #assert sf_setup_valid S sp ;;
  st ← get sf_st_loc ;;
  #assert ~~ isSome st ;;
  done ← get sf_done_loc ;;
  #assert ~~ done ;;
  '(sk, pk) ← sf_keygen S sp ;;
  #put sf_st_loc := Some (sk, pk) ;;
  ret pk.

(* Every admitted signing query is logged before validity or success is known,
   so a forgery on an attempted message never counts. *)
Definition sign_body (q_s : nat) (cm : sf_Msg S) :
    raw_code ('option (sf_Sig S)) :=
  st ← getSome sf_st_loc ;;
  done ← get sf_done_loc ;;
  #assert ~~ done ;;
  count ← get sf_scnt_loc ;;
  #assert (count < q_s) ;;
  #put sf_scnt_loc := count.+1 ;;
  log ← get sf_log_loc ;;
  #put sf_log_loc := cm :: log ;;
  if sf_message_valid S cm then
    #put sf_st_loc := Some (sf_sign_next S st.1 cm, st.2) ;;
    match sf_sign_query S st.1 cm with
    | None => ret None
    | Some x =>
        md ← shared_lookup x ;;
        ret (sf_sign_finish S st.1 cm md)
    end
  else ret None.

(* Only external calls spend q_h; repeats and domain refusals spend a slot. *)
Definition hash_body (q_h : nat) (x : sf_Hin S) :
    raw_code ('option (sf_Hout S)) :=
  done ← get sf_done_loc ;;
  #assert ~~ done ;;
  count ← get sf_hcnt_loc ;;
  #assert (count < q_h) ;;
  #put sf_hcnt_loc := count.+1 ;;
  if sf_hash_valid S x then
    md ← shared_lookup x ;;
    ret (Some md)
  else ret None.

Definition check_body (candidate : sf_Msg S × sf_Sig S) : raw_code 'bool :=
  st ← getSome sf_st_loc ;;
  done ← get sf_done_loc ;;
  #assert ~~ done ;;
  #put sf_done_loc := true ;;
  log ← get sf_log_loc ;;
  if sf_message_valid S candidate.1 then
    match sf_verify_query S st.2 candidate.1 candidate.2 with
    | None => ret false
    | Some x =>
        md ← shared_lookup x ;;
        ret (sf_verify_finish S st.2 candidate.1 candidate.2 md &&
             (candidate.1 \notin log))
    end
  else ret false.

(* Every read, parse and potentially partial sampler is common to both bits.
   The terminal lookup is outside q_h, giving q_h + q_s + 1 total lookups. *)
Definition forge_body (b : bool) (candidate : sf_Msg S × sf_Sig S) :
    raw_code 'bool :=
  verdict ← check_body candidate ;;
  ret (b && verdict).

Definition EUCMA_game (q_s q_h : nat) (b : bool) : game I_EUCMA.
Proof.
  notypeclasses refine [package sf_locations;
    [ GEN ] : { sf_Setup S ~> sf_Pk S } (sp) { gen_body sp };
    [ SIGN ] : { sf_Msg S ~> 'option (sf_Sig S) } (cm) { sign_body q_s cm };
    [ HASH ] : { sf_Hin S ~> 'option (sf_Hout S) } (x) { hash_body q_h x };
    [ FORGE ] : { sf_Msg S × sf_Sig S ~> 'bool } (c) { forge_body b c }
  ].
  ssprove_valid.
  all: unfold forge_body, check_body, hash_body, sign_body, gen_body,
    shared_lookup.
  all: ssprove_valid.
Defined.

Definition measure (c : raw_code (sf_Msg S × sf_Sig S)) : raw_code 'bool :=
  candidate ← c ;;
  opr (mkopsig FORGE (sf_Msg S × sf_Sig S) 'bool) candidate (fun b => ret b).

Lemma prefix_sub : fsubmap I_EUCMA_prefix I_EUCMA.
Proof.
  apply fhas_fsubmap => kv hkv.
  fmap_invert hkv; by fmap_solve.
Qed.

(* An EU-CMA adversary runs prefix code for its queries and returns one
   candidate forgery, which exactly one terminal FORGE call judges. The
   adversary cannot call FORGE itself or return its own success bit. *)
Definition canonical_forger (LA : Locations) (c : raw_code (sf_Msg S × sf_Sig S))
    (vc : ValidCode LA I_EUCMA_prefix c) : package I_EUCMA A_export.
Proof.
  notypeclasses refine [package LA;
    [ RUN.1 ] : { 'unit ~> 'bool } (_) { measure c }
  ].
  ssprove_valid.
  unfold measure.
  eapply valid_bind.
  - exact: valid_injectMap c prefix_sub vc.
  - move=> candidate.
    apply: valid_opr => [|v]; first by fmap_solve.
    exact: valid_ret.
Defined.

End Experiment.
End stateful_rom.

Module path_rom.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(** Signing requests select a path, but freshness is over messages alone.
   Every admitted signing attempt is logged, including failures. Preparation
   returns persistent successor state separately from the optional signature.
   A single shared table supplies the ROM to signing, verification and external
   queries. The terminal verifier executes identically in both experiments
   before the real/ideal bit gates its verdict. Preparation contains no heap
   access and must not compute an uncharged random-oracle digest. *)
Record path_rom_scheme := {
  ps_Sk : choice_type;
  ps_Pk : choice_type;
  ps_Setup : choice_type;
  ps_Msg : choice_type;
  ps_Sig : choice_type;
  ps_Aux : choice_type;
  ps_Hin : choice_type;
  ps_Hout : choice_type;
  ps_setup_valid : ps_Setup -> bool;
  ps_message_valid : ps_Msg -> bool;
  ps_hash_valid : ps_Hin -> bool;
  ps_keygen : ps_Setup -> dist (ps_Sk × ps_Pk);
  ps_digest : dist ps_Hout;
  ps_sign_prepare : ps_Sk -> ps_Msg -> bool ->
    dist (ps_Sk × ('option ps_Hin × ps_Aux));
  ps_sign_finish : ps_Aux -> option ps_Hout -> option ps_Sig;
  ps_verify_query : ps_Pk -> ps_Msg -> ps_Sig -> option ps_Hin;
  ps_verify_finish : ps_Pk -> ps_Msg -> ps_Sig -> option ps_Hout -> bool
}.

Definition GEN : nat := 3000.
Definition SIGN : nat := 3001.
Definition HASH : nat := 3002.
Definition FORGE : nat := 3003.
Definition ps_scnt_loc := mkloc 3002 (0 : nat).
Definition ps_hcnt_loc := mkloc 3003 (0 : nat).
Definition ps_done_loc := mkloc 3004 false.

Section Experiment.
Context (S : path_rom_scheme).

Definition ps_st_loc := mkloc 3000 (None : option (ps_Sk S × ps_Pk S)).
Definition ps_log_loc := mkloc 3001 ([::] : seq (ps_Msg S)).
Definition ps_rom_loc :=
  mkloc 3005 (emptym : chMap (ps_Hin S) (ps_Hout S)).
Definition ps_locations : Locations :=
  [fmap ps_st_loc; ps_log_loc; ps_scnt_loc; ps_hcnt_loc;
    ps_done_loc; ps_rom_loc].

Definition I_EUCMA_prefix :=
  [interface
    [ GEN ] : { ps_Setup S ~> ps_Pk S };
    [ SIGN ] : { ps_Msg S × 'bool ~> 'option (ps_Sig S) };
    [ HASH ] : { ps_Hin S ~> 'option (ps_Hout S) }
  ].
Definition I_EUCMA :=
  [interface
    [ GEN ] : { ps_Setup S ~> ps_Pk S };
    [ SIGN ] : { ps_Msg S × 'bool ~> 'option (ps_Sig S) };
    [ HASH ] : { ps_Hin S ~> 'option (ps_Hout S) };
    [ FORGE ] : { ps_Msg S × ps_Sig S ~> 'bool }
  ].

Definition shared_lookup (x : ps_Hin S) : raw_code (ps_Hout S) :=
  table ← get ps_rom_loc ;;
  match getm table x with
  | Some md => ret md
  | None =>
      md ← ps_digest S ;;
      #put ps_rom_loc := setm table x md ;;
      ret md
  end.

Definition optional_lookup (x : option (ps_Hin S)) :
    raw_code ('option (ps_Hout S)) :=
  match x with
  | None => ret None
  | Some x => md ← shared_lookup x ;; ret (Some md)
  end.

Definition gen_body (sp : ps_Setup S) : raw_code (ps_Pk S) :=
  #assert ps_setup_valid S sp ;;
  st ← get ps_st_loc ;;
  #assert ~~ isSome st ;;
  done ← get ps_done_loc ;;
  #assert ~~ done ;;
  '(sk, pk) ← ps_keygen S sp ;;
  #put ps_st_loc := Some (sk, pk) ;;
  ret pk.

(* Every admitted signing query is logged before validity or success is known,
   so a forgery on an attempted message never counts. *)
Definition sign_body (q_s : nat) (q : ps_Msg S × 'bool) :
    raw_code ('option (ps_Sig S)) :=
  st ← getSome ps_st_loc ;;
  done ← get ps_done_loc ;;
  #assert ~~ done ;;
  count ← get ps_scnt_loc ;;
  #assert (count < q_s) ;;
  #put ps_scnt_loc := count.+1 ;;
  log ← get ps_log_loc ;;
  #put ps_log_loc := q.1 :: log ;;
  if ps_message_valid S q.1 then
    '(sk', (query, aux)) ← ps_sign_prepare S st.1 q.1 q.2 ;;
    #put ps_st_loc := Some (sk', st.2) ;;
    md ← optional_lookup query ;;
    ret (ps_sign_finish S aux md)
  else ret None.

(* Only external calls spend q_h; repeats and domain refusals spend a slot. *)
Definition hash_body (q_h : nat) (x : ps_Hin S) :
    raw_code ('option (ps_Hout S)) :=
  done ← get ps_done_loc ;;
  #assert ~~ done ;;
  count ← get ps_hcnt_loc ;;
  #assert (count < q_h) ;;
  #put ps_hcnt_loc := count.+1 ;;
  if ps_hash_valid S x then
    md ← shared_lookup x ;;
    ret (Some md)
  else ret None.

Definition check_body (candidate : ps_Msg S × ps_Sig S) : raw_code 'bool :=
  st ← getSome ps_st_loc ;;
  done ← get ps_done_loc ;;
  #assert ~~ done ;;
  #put ps_done_loc := true ;;
  log ← get ps_log_loc ;;
  if ps_message_valid S candidate.1 then
    md ← optional_lookup
      (ps_verify_query S st.2 candidate.1 candidate.2) ;;
    ret (ps_verify_finish S st.2 candidate.1 candidate.2 md &&
         (candidate.1 \notin log))
  else ret false.

(* Every read, parse and potentially partial sampler is common to both bits.
   The terminal lookup is outside q_h, giving q_h + q_s + 1 total lookups. *)
Definition forge_body (b : bool) (candidate : ps_Msg S × ps_Sig S) :
    raw_code 'bool :=
  verdict ← check_body candidate ;;
  ret (b && verdict).

Definition EUCMA_game (q_s q_h : nat) (b : bool) : game I_EUCMA.
Proof.
  notypeclasses refine [package ps_locations;
    [ GEN ] : { ps_Setup S ~> ps_Pk S } (sp) { gen_body sp };
    [ SIGN ] : { ps_Msg S × 'bool ~> 'option (ps_Sig S) } (q) {
      sign_body q_s q };
    [ HASH ] : { ps_Hin S ~> 'option (ps_Hout S) } (x) {
      hash_body q_h x };
    [ FORGE ] : { ps_Msg S × ps_Sig S ~> 'bool } (c) {
      forge_body b c }
  ].
  ssprove_valid.
  all: unfold forge_body, check_body, hash_body, sign_body, gen_body,
    optional_lookup, shared_lookup.
  all: ssprove_valid.
Defined.

Definition measure (c : raw_code (ps_Msg S × ps_Sig S)) : raw_code 'bool :=
  candidate ← c ;;
  opr (mkopsig FORGE (ps_Msg S × ps_Sig S) 'bool) candidate
    (fun b => ret b).

Lemma prefix_sub : fsubmap I_EUCMA_prefix I_EUCMA.
Proof.
  apply fhas_fsubmap => kv hkv.
  fmap_invert hkv; by fmap_solve.
Qed.

(* An EU-CMA adversary runs prefix code for its queries and returns one
   candidate forgery, which exactly one terminal FORGE call judges. The
   adversary cannot call FORGE itself or return its own success bit. *)
Definition canonical_forger (LA : Locations)
    (c : raw_code (ps_Msg S × ps_Sig S))
    (vc : ValidCode LA I_EUCMA_prefix c) : package I_EUCMA A_export.
Proof.
  notypeclasses refine [package LA;
    [ RUN.1 ] : { 'unit ~> 'bool } (_) { measure c }
  ].
  ssprove_valid.
  unfold measure.
  eapply valid_bind.
  - exact: valid_injectMap c prefix_sub vc.
  - move=> candidate.
    apply: valid_opr => [|v]; first by fmap_solve.
    exact: valid_ret.
Defined.

End Experiment.
End path_rom.

(** Interleaved target-subset resilience (ITSR) of a keyed hash. A new public
   game is needed because no existing game expresses subset coverage of
   random-key digests. The stateless message hash enters the proof through
   this standard-model notion, not as a random oracle, and the game has no
   evaluation oracle or query counter for it.
   The data are a keyed hash, an entry type, a map g from a key and a message
   to a set of entries, and a budget q. IQUERY samples a fresh key, logs it
   with the message and returns it, at most q times. ICHECK is terminal. It
   wins with a candidate that is new and whose entries all lie in the union
   of the logged entry sets. Both oracles do every aborting read and flag
   update before the real or ideal bit, which only gates the final answer.
   Independent keys may collide, so there is no uniqueness requirement. *)
Module itsr.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section ITSRGame.
Context (F : khf) (E : ordType) (g : kh_K F -> kh_M F -> {fset E})
        (q : nat).

Definition IQUERY : nat := 3250.
Definition ICHECK : nat := 3251.

Definition itsr_log_loc := mkloc 3250 ([::] : seq (kh_K F × kh_M F)).
Definition itsr_count_loc := mkloc 3251 (0 : nat).
Definition itsr_done_loc := mkloc 3252 (false : bool).

Definition I_ITSR :=
  [interface
    [ IQUERY ] : { kh_M F ~> kh_K F } ;
    [ ICHECK ] : { kh_K F × kh_M F ~> 'bool }
  ].

(* The candidate wins when it is new and its entry set lies in the union of
   the logged entry sets. *)
Definition itsr_win (log : seq (kh_K F × kh_M F))
    (candidate : kh_K F × kh_M F) : bool :=
  (candidate \notin log) &&
  fsubset (g candidate.1 candidate.2)
    (\bigcup_(km <- log) g km.1 km.2)%fset.

(* Both oracles abort on the same conditions in both branches. The bit only
   gates the final answer. *)
Definition ITSR_game (b : bool) : game I_ITSR :=
  [package [fmap itsr_log_loc ; itsr_count_loc ; itsr_done_loc ] ;
    [ IQUERY ] : { kh_M F ~> kh_K F } (m) {
      done ← get itsr_done_loc ;;
      #assert ~~ done ;;
      count ← get itsr_count_loc ;;
      #assert (count < q)%N ;;
      #put itsr_count_loc := count.+1 ;;
      k ← kh_dK F ;;
      log ← get itsr_log_loc ;;
      #put itsr_log_loc := rcons log (k, m) ;;
      ret k
    } ;
    [ ICHECK ] : { kh_K F × kh_M F ~> 'bool } (candidate) {
      done ← get itsr_done_loc ;;
      #assert ~~ done ;;
      #put itsr_done_loc := true ;;
      log ← get itsr_log_loc ;;
      ret (b && itsr_win log candidate)
    }
  ].

End ITSRGame.
End itsr.
(** ** Signed static-class DSPR

    Ordinary SM-TCR and SM-PRE do not express the decisional second-preimage
    baseline required by OpenPRE. DSPR commits sixteen-byte inputs at distinct
    tweaks in a static target class, reveals the shared seed, and accepts one
    terminal guess. The baseline tests second-preimage existence over exactly
    the finite sixteen-byte domain. Its advantage is the positive part of the
    signed success difference for a candidate-producing prefix; the prefix
    cannot inspect or negate the terminal answer. EVAL excludes the whole
    target class. All aborting reads and phase checks precede the game bit. *)

Module byte_domain.

Definition byte_fin : finType :=
  HB.pack (word U8) (CanIsFinite (@ord_of_wordK 8)).

End byte_domain.

Module dspr.
Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Close Scope Z_scope.
#[local] Open Scope ring_scope.

Definition node : choice_type := chTuple ('word U8) 16.
Definition finite_node : finType :=
  [the finType of 16.-tuple byte_domain.byte_fin].

Definition second_preimage {X : finType} {Y : eqType} (f : X -> Y) (x : X) :=
  [exists z : X, (z != x) && (f z == f x)].

Section Game.
Context (T : thf) (encode : node -> th_M T)
    (target_class : th_T T -> bool) (p : nat).

Definition DQUERY : nat := 3200.
Definition DGETPP : nat := 3201.
Definition DCHECK : nat := 3202.
Definition DRUN : nat := 3203.

Definition pp_loc := mkloc 3210 (None : option (th_PP T)).
Definition targets_loc := mkloc 3211 (emptym : chMap 'nat (th_T T × node)).
Definition tweaks_loc := mkloc 3212 ([::] : seq (th_T T)).
Definition revealed_loc := mkloc 3213 false.
Definition done_loc := mkloc 3214 false.
Definition locations :=
  [fmap pp_loc; targets_loc; tweaks_loc; revealed_loc; done_loc].

Definition I_DSPR_prefix := [interface
  [ DQUERY ] : { th_T T × node ~> th_N T };
  [ DGETPP ] : { 'unit ~> th_PP T };
  [ EVAL ] : { th_T T × th_M T ~> th_N T }
].
Definition I_DSPR := [interface
  [ DQUERY ] : { th_T T × node ~> th_N T };
  [ DGETPP ] : { 'unit ~> th_PP T };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ DCHECK ] : { 'nat × 'bool ~> 'bool }
].
Definition candidate_export := [interface [ DRUN ] : { 'unit ~> 'nat × 'bool }].

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get pp_loc ;;
  match ppo with
  | Some pp => ret pp
  | None => pp ← th_dPP T ;; #put pp_loc := Some pp ;; ret pp
  end.

#[export] Instance get_pp_valid (I : Interface) : ValidCode locations I get_pp.
Proof. rewrite /get_pp /locations. ssprove_valid. Qed.

Definition has_second_preimage pp t (x : node) : bool :=
  @second_preimage finite_node _ (fun z => th_eval T pp t (encode z)) x.

(** All initialization, phase and terminal checks precede the bit. A missing
    target returns false on both sides; it never changes protocol aborts. *)
Definition check_body (b : bool) (candidate : nat * bool) : raw_code 'bool :=
  done ← get done_loc ;;
  #assert ~~ done ;;
  revealed ← get revealed_loc ;;
  #assert revealed ;;
  pp ← getSome pp_loc ;;
  targets ← get targets_loc ;;
  #put done_loc := true ;;
  match getm targets candidate.1 with
  | None => ret false
  | Some (t, x) =>
      let sp := has_second_preimage pp t x in
      ret (if b then sp == candidate.2 else sp)
  end.

#[export] Instance check_valid (I : Interface) b candidate :
  ValidCode locations I (check_body b candidate).
Proof. rewrite /check_body /locations. ssprove_valid. Qed.

Definition DSPR_game (b : bool) : game I_DSPR :=
  [package locations;
    [ DQUERY ] : { th_T T × node ~> th_N T } '(t, x) {
      done ← get done_loc ;; #assert ~~ done ;;
      #assert target_class t ;;
      revealed ← get revealed_loc ;; #assert ~~ revealed ;;
      tweaks ← get tweaks_loc ;;
      #assert (size tweaks < p)%nat ;; #assert t \notin tweaks ;;
      targets ← get targets_loc ;;
      #put targets_loc := setm targets (size tweaks) (t, x) ;;
      #put tweaks_loc := rcons tweaks t ;;
      pp ← get_pp ;; ret (th_eval T pp t (encode x))
    };
    [ DGETPP ] : { 'unit ~> th_PP T } (_) {
      done ← get done_loc ;; #assert ~~ done ;;
      pp ← get_pp ;; #put revealed_loc := true ;; ret pp
    };
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      done ← get done_loc ;; #assert ~~ done ;;
      #assert ~~ target_class t ;;
      pp ← get_pp ;; ret (th_eval T pp t m)
    };
    [ DCHECK ] : { 'nat × 'bool ~> 'bool } (candidate) {
      check_body b candidate
    }
  ].

Definition measure (B : package I_DSPR_prefix candidate_export) :
    package I_DSPR A_export.
Proof.
notypeclasses refine [package (loc B);
  [ RUN.1 ] : { 'unit ~> 'bool } (_) {
    candidate ← resolve B (mkopsig DRUN 'unit ('nat × 'bool)) tt ;;
    opr (mkopsig DCHECK ('nat × 'bool) 'bool) candidate (fun b => ret b)
  }
].
ssprove_valid.
eapply valid_injectMap; last eapply valid_resolve; try exact: pack_valid.
- apply fhas_fsubmap => kv hkv. fmap_invert hkv; by fmap_solve.
- by fmap_solve.
Defined.

End Game.

Definition success_gap (G : bool -> nom_package) (A : nom_package) : R :=
  Num.max 0 (Pr' (A ∘ G true)%sep true - Pr' (A ∘ G false)%sep true).

Definition AdvOf {T : thf} (G : bool -> nom_package)
    (B : package (I_DSPR_prefix T) candidate_export) : R :=
  success_gap G (measure T B).

End dspr.
