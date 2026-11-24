(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.message

    Both message-randomizer members use the combined PRF cache. Stateless
    deterministic signing supplies the public seed; hedged signing draws its
    optional randomness before consulting the same persistent cache. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo
  games.prf_memo_state games.prf_memo_real games.prf_memo_coupling
  toolkit.relational_rules toolkit.byte_sampling.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import prf.inputs.
From Shrincs.internal.ssprove.shrincs Require Import prf.inputs.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_prf_msg_randomness (hedged : bool) (pp : bytes 16) : dist (bytes 16).
Proof.
notypeclasses refine {code if hedged then (dBytes 16 : raw_code (bytes 16)) else ret pp }.
ssprove_valid.
Defined.

Definition shrincs_prf_msg_query (m : kh_M shrincs_khf_prf_msg) : raw_code (bytes 16) :=
  call [ MQUERY ] : { kh_M shrincs_khf_prf_msg ~> bytes 16 } m.

Definition shrincs_prf_msg_stateless hedged pp message : raw_code (bytes 16) :=
  random ← shrincs_prf_msg_randomness hedged pp ;;
  shrincs_prf_msg_query (shrincs_slh_prf_msg_input random message).

Definition shrincs_prf_msg_stateless_real hedged pp sk message : raw_code (bytes 16) :=
  random ← shrincs_prf_msg_randomness hedged pp ;;
  ret (kh_eval shrincs_khf_prf_msg sk (shrincs_slh_prf_msg_input random message)).

Definition shrincs_prf_msg_stateless_ideal hedged pp message tab :=
  random ← shrincs_prf_msg_randomness hedged pp ;;
  prf_memo_lookup shrincs_khf_prf_msg tab (shrincs_slh_prf_msg_input random message).

Lemma shrincs_prf_msg_stateless_valid L hedged pp message :
  ValidCode L (I_PRF_memo shrincs_khf_prf_msg)
    (shrincs_prf_msg_stateless hedged pp message).
Proof.
rewrite /shrincs_prf_msg_stateless /shrincs_prf_msg_query.
ssprove_valid.
Qed.

Lemma shrincs_prf_msg_stateless_deterministic pp message :
  shrincs_prf_msg_stateless false pp message =
    shrincs_prf_msg_query (shrincs_slh_prf_msg_input pp message).
Proof. reflexivity. Qed.

Lemma shrincs_prf_msg_stateless_hedged pp message :
  shrincs_prf_msg_stateless true pp message =
  (random ← dBytes 16 ;;
    shrincs_prf_msg_query (shrincs_slh_prf_msg_input random message)).
Proof. reflexivity. Qed.

Lemma shrincs_prf_msg_budget cnt signed q_s :
  cnt <= signed -> signed < q_s -> cnt < q_s.
Proof. exact: leq_ltn_trans. Qed.

Lemma r_shrincs_prf_msg_stateless_real (L : Locations) q_s qs cnt sk
    hedged pp message :
  (prf_memo_tab_loc shrincs_khf_prf_msg).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf_msg).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L -> cnt < q_s ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel shrincs_khf_prf_msg L qs cnt (s0,s1) /\
      get_heap s1 (prf.prf_k_loc shrincs_khf_prf_msg) = Some sk /\
      prf_memo_eval shrincs_khf_prf_msg
        (get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg)) sk ⦄
    shrincs_prf_msg_stateless_real hedged pp sk message
    ≈ code_link (code_link (shrincs_prf_msg_stateless hedged pp message)
        (R_prf_memo shrincs_khf_prf_msg q_s))
        (prf.PRF_game shrincs_khf_prf_msg q_s true)
    ⦃ fun '(y0,s0) '(y1,s1) => y0 = y1 /\
      get_heap s1 (prf.prf_k_loc shrincs_khf_prf_msg) = Some sk /\
      prf_memo_eval shrincs_khf_prf_msg
        (get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg)) sk /\
      exists qs', prf_memo_rel shrincs_khf_prf_msg L qs' cnt.+1 (s0,s1) ⦄.
Proof.
move=> ht hq hc hb.
rewrite /shrincs_prf_msg_stateless /shrincs_prf_msg_stateless_real !code_link_bind.
rewrite !(code_link_scheme _ _ _ _ (prog_valid (shrincs_prf_msg_randomness hedged pp))).
eapply r_scheme_bind; first exact: prog_valid.
move=> random.
rewrite /shrincs_prf_msg_query /= bind_ret.
exact (@r_prf_memo_real_lookup shrincs_khf_prf_msg L q_s qs cnt sk
  (shrincs_slh_prf_msg_input random message) ht hq hc hb).
Qed.

Lemma r_shrincs_prf_msg_stateless_ideal (L : Locations) q_s qs cnt tab
    hedged pp message :
  (prf_memo_tab_loc shrincs_khf_prf_msg).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf_msg).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L -> cnt < q_s ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel shrincs_khf_prf_msg L qs cnt (s0,s1) /\
      get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg) = tab ⦄
    shrincs_prf_msg_stateless_ideal hedged pp message tab
    ≈ code_link (code_link (shrincs_prf_msg_stateless hedged pp message)
        (R_prf_memo shrincs_khf_prf_msg q_s))
        (prf.PRF_game shrincs_khf_prf_msg q_s false)
    ⦃ fun '(y0,s0) '(y1,s1) => y0.1 = y1 /\
      get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg) = y0.2 /\
      exists qs', prf_memo_rel shrincs_khf_prf_msg L qs' cnt.+1 (s0,s1) ⦄.
Proof.
move=> ht hq hc hb.
rewrite /shrincs_prf_msg_stateless /shrincs_prf_msg_stateless_ideal !code_link_bind.
rewrite !(code_link_scheme _ _ _ _ (prog_valid (shrincs_prf_msg_randomness hedged pp))).
eapply r_bind with (mid := fun '(r0,s0) '(r1,s1) => r0 = r1 /\
  (prf_memo_rel shrincs_khf_prf_msg L qs cnt (s0,s1) /\
   get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg) = tab)).
- eapply (@r_reflexivity_alt _ emptym (fun '(s0,s1) =>
    prf_memo_rel shrincs_khf_prf_msg L qs cnt (s0,s1) /\
    get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg) = tab)); first exact: prog_valid.
  + by move=> [a T] ha.
  + by move=> [a T] v ha.
- move=> r0 r1.
  apply rpre_hypothesis_rule => s0 s1 [he hr].
  subst r0.
  eapply rpre_weaken_rule with (pre := fun '(t0,t1) =>
    prf_memo_rel shrincs_khf_prf_msg L qs cnt (t0,t1) /\
    get_heap t1 (prf_memo_tab_loc shrincs_khf_prf_msg) = tab);
    last by move=> t0 t1 [/= -> ->].
  rewrite /shrincs_prf_msg_query /= bind_ret.
  exact (@r_prf_memo_ideal_lookup shrincs_khf_prf_msg L q_s qs cnt tab
    (shrincs_slh_prf_msg_input r1 message) ht hq hc hb).
Qed.

Definition shrincs_prf_msg_stateful pp a message :=
  shrincs_prf_msg_query (shrincs_fxmss_prf_msg_input pp a message).

Lemma r_shrincs_prf_msg_stateful_real (L : Locations) q_s qs cnt sk pp a message :
  (prf_memo_tab_loc shrincs_khf_prf_msg).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf_msg).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L -> cnt < q_s ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel shrincs_khf_prf_msg L qs cnt (s0,s1) /\
      get_heap s1 (prf.prf_k_loc shrincs_khf_prf_msg) = Some sk /\
      prf_memo_eval shrincs_khf_prf_msg
        (get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg)) sk ⦄
    ret (kh_eval shrincs_khf_prf_msg sk (shrincs_fxmss_prf_msg_input pp a message))
    ≈ code_link (code_link (shrincs_prf_msg_stateful pp a message)
        (R_prf_memo shrincs_khf_prf_msg q_s))
        (prf.PRF_game shrincs_khf_prf_msg q_s true)
    ⦃ fun '(y0,s0) '(y1,s1) => y0 = y1 /\
      get_heap s1 (prf.prf_k_loc shrincs_khf_prf_msg) = Some sk /\
      prf_memo_eval shrincs_khf_prf_msg
        (get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg)) sk /\
      exists qs', prf_memo_rel shrincs_khf_prf_msg L qs' cnt.+1 (s0,s1) ⦄.
Proof.
move=> ht hq hc hb.
rewrite /shrincs_prf_msg_stateful /shrincs_prf_msg_query /= bind_ret.
exact (@r_prf_memo_real_lookup shrincs_khf_prf_msg L q_s qs cnt sk
  (shrincs_fxmss_prf_msg_input pp a message) ht hq hc hb).
Qed.

Lemma r_shrincs_prf_msg_stateful_ideal (L : Locations) q_s qs cnt tab pp a message :
  (prf_memo_tab_loc shrincs_khf_prf_msg).1 \in domm L ->
  (prf.prf_qs_loc shrincs_khf_prf_msg).1 \in domm L ->
  prf_memo_cnt_loc.1 \in domm L -> cnt < q_s ->
  ⊢ ⦃ fun '(s0,s1) => prf_memo_rel shrincs_khf_prf_msg L qs cnt (s0,s1) /\
      get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg) = tab ⦄
    prf_memo_lookup shrincs_khf_prf_msg tab (shrincs_fxmss_prf_msg_input pp a message)
    ≈ code_link (code_link (shrincs_prf_msg_stateful pp a message)
        (R_prf_memo shrincs_khf_prf_msg q_s))
        (prf.PRF_game shrincs_khf_prf_msg q_s false)
    ⦃ fun '(y0,s0) '(y1,s1) => y0.1 = y1 /\
      get_heap s1 (prf_memo_tab_loc shrincs_khf_prf_msg) = y0.2 /\
      exists qs', prf_memo_rel shrincs_khf_prf_msg L qs' cnt.+1 (s0,s1) ⦄.
Proof.
move=> ht hq hc hb.
rewrite /shrincs_prf_msg_stateful /shrincs_prf_msg_query /= bind_ret.
exact (@r_prf_memo_ideal_lookup shrincs_khf_prf_msg L q_s qs cnt tab
  (shrincs_fxmss_prf_msg_input pp a message) ht hq hc hb).
Qed.
