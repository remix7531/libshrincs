(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.sampling.hop

    Static target-collision hops of the stateless endpoint. A hop is a target
    class together with the pre-reveal queries of the universe of honest hash
    calls and a witness extractor. The filtered endpoint rejects every forgery
    that a filter excludes; the reduction commits the class calls of the
    universe, reveals the public seed and routes the witness of an accepted
    forgery to the collision game. The hop equates the advantage between the
    endpoint and its filtered version with the advantage against the game. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core
  toolkit.relational_rules toolkit.denotational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.xmss model.fors model.hypertree model.signature bridge.model
  bridge.table games.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog filter.
From mathcomp Require Import word_ssrZ word reals.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

#[local] Arguments smtcr.SMTCR_game : simpl never.
Local Opaque smtcr.SMTCR_game.

(* ------------------------------------------------------------------ *)
(** ** Hop data *)

Record slh_tcr_hop := {
  hop_cls : tweak -> bool;
  hop_p : nat;
  hop_pin : tweak;
  hop_calls : bytes 16 -> shrincs_slh_secret_table -> seq tcr_call;
  hop_univ : shrincs_slh_secret_table -> raw_code 'unit;
  hop_wit : shrincs_slh_secret_table -> slh_public_key ->
    slh_message -> slh_signature -> option (nat * tcr_msg);
}.

Definition hop_targets (hop : slh_tcr_hop) pp keys : seq tcr_call :=
  class_calls (hop_cls hop) (hop_calls hop pp keys).

Record slh_tcr_hop_ok (hop : slh_tcr_hop) : Prop := {
  hop_univ_valid : forall (L : Locations) keys,
    ValidCode L (smtcr.I_SMTCR shrincs_thf) (hop_univ hop keys);
  hop_univ_known : forall keys,
    kprog (hop_cls hop) (hop_p hop) (hop_univ hop keys) (fun _ => tt)
      (fun pp => hop_calls hop pp keys);
  hop_pin_class : ~~ hop_cls hop (hop_pin hop);
  hop_fresh : forall pp keys, uniq (unzip1 (hop_targets hop pp keys));
  hop_budget : forall pp keys, size (hop_targets hop pp keys) <= hop_p hop;
  hop_wit_ok : forall keys pk cm sg j m,
    pk.2 = slh_model_root pk.1 keys ->
    slh_message_valid cm ->
    slh_dsa_verify cm.2 sg cm.1 pk.1 pk.2 ->
    hop_wit hop keys pk cm sg = Some (j, m) ->
    exists t m0,
      [/\ qnth (hop_targets hop pk.1 keys) j = Some (t, m0), m != m0 &
          Th pk.1 t m = Th pk.1 t m0]
}.

(* ------------------------------------------------------------------ *)
(** ** Reduction *)

Definition slh_tcr_gen (hop : slh_tcr_hop) : raw_code slh_public_key :=
  st ← get slh_state_loc ;;
  #assert ~~ isSome st ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  _ ← opr tcr_eval_op (hop_pin hop, [::]) (fun y => ret y) ;;
  keys ← slh_sample_keys slh_secret_schedule ;;
  _ ← hop_univ hop keys ;;
  pp ← opr tcr_reveal_op tt (fun y => ret y) ;;
  #put slh_state_loc := Some (keys, (pp, slh_model_root pp keys)) ;;
  ret (pp, slh_model_root pp keys).

Definition slh_tcr_check (hop : slh_tcr_hop) (K : slh_filter)
    (candidate : slh_message * slh_signature) : raw_code 'bool :=
  st ← getSome slh_state_loc ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  log ← get slh_log_loc ;;
  #put slh_done_loc := true ;;
  if slh_accept K st log candidate then
    match hop_wit hop st.1 st.2 candidate.1 candidate.2 with
    | Some (j, m) => opr tcr_check_op (j, m) (fun b => ret b)
    | None => ret true
    end
  else ret false.

Definition R_slh_tcr (hop : slh_tcr_hop) (hok : slh_tcr_hop_ok hop)
    (hedged : bool) (q_s : nat) (K : slh_filter) :
    package (smtcr.I_SMTCR shrincs_thf) slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_tcr_gen hop };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_sign_body hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_tcr_check hop K c }
].
ssprove_valid.
all: unfold slh_tcr_gen, slh_sign_body, slh_tcr_check, slh_randomizer.
all: ssprove_valid.
- exact: slh_sample_keys_valid.
- exact (hop_univ_valid hop hok _ _).
Defined.

(* ------------------------------------------------------------------ *)
(** ** Invariant *)

Definition slh_service_locs : Locations :=
  [fmap tcr_pp_loc; tcr_tgts_loc; tcr_tws_loc; tcr_rev_loc].

Definition slh_hop_rel (hop : slh_tcr_hop)
    (sto : option (shrincs_slh_secret_table * slh_public_key))
    (po : option (bytes 16)) (tg : {fmap nat -> tweak * tcr_msg})
    (tw : seq tweak) (rv : bool) : Prop :=
  match sto with
  | None => [/\ po = None, tg = emptym, tw = [::] & rv = false]
  | Some st =>
      let targets := hop_targets hop st.2.1 st.1 in
      [/\ st.2.2 = slh_model_root st.2.1 st.1, po = Some st.2.1,
          tg = qmap_from 0 targets, tw = unzip1 targets & rv = true]
  end.

Definition slh_hop_inv (hop : slh_tcr_hop) : precond :=
  heap_ignore slh_service_locs ⋊
  rel_app [:: (rhs, slh_state_loc); (rhs, tcr_pp_loc); (rhs, tcr_tgts_loc);
    (rhs, tcr_tws_loc); (rhs, tcr_rev_loc)] (slh_hop_rel hop).

Arguments slh_hop_inv : simpl never.

Lemma slh_hop_invE hop h0 h1 :
  slh_hop_inv hop (h0, h1) ->
  heap_ignore slh_service_locs (h0, h1) /\
  slh_hop_rel hop (get_heap h1 slh_state_loc) (get_heap h1 tcr_pp_loc)
    (get_heap h1 tcr_tgts_loc) (get_heap h1 tcr_tws_loc)
    (get_heap h1 tcr_rev_loc).
Proof. by move=> [h2 h3]; split. Qed.

Lemma slh_hop_inv_get hop l :
  l.1 \notin domm slh_service_locs -> get_pre_cond l (slh_hop_inv hop).
Proof.
move=> hl h0 h1 /slh_hop_invE [he _].
exact: he l hl.
Qed.

Local Opaque slh_hop_rel.

Lemma slh_hop_inv_put hop (l : Location) (v : l) :
  l.1 \notin [:: 44; 45; 46; 47; 3100] ->
  put_pre_cond l v (slh_hop_inv hop).
Proof.
rewrite !inE !negb_or.
move=> /andP [h44 /andP [h45 /andP [h46 /andP [h47 hst]]]].
rewrite /slh_hop_inv.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
apply: put_pre_cond_rel_app.
change (l.1 \notin [:: 3100; 44; 45; 46; 47]).
by rewrite !inE !negb_or hst h44 h45 h46 h47.
Qed.

Lemma slh_hop_inv_initial hop : slh_hop_inv hop (empty_heap, empty_heap).
Proof.
rewrite /slh_hop_inv.
split.
- by move=> l hl.
- change (slh_hop_rel hop None None emptym [::] false).
  cbv delta [slh_hop_rel].
  by split.
Qed.

(* ------------------------------------------------------------------ *)
(** ** SIGN *)

Lemma slh_hop_sign_stable hop hedged q_s cm :
  code_stable (slh_hop_inv hop) (slh_sign_body hedged q_s cm).
Proof.
rewrite /slh_sign_body.
simpl.
split.
- apply: slh_hop_inv_get; rewrite /slh_service_locs; fmap_solve.
- move=> sto.
  case: sto => [st|]; last by [].
  simpl.
  split; first (apply: slh_hop_inv_get; rewrite /slh_service_locs; fmap_solve).
  move=> done.
  case: done; first by [].
  simpl.
  split; first (apply: slh_hop_inv_get; rewrite /slh_service_locs; fmap_solve).
  move=> count.
  case: (count < q_s); last by [].
  simpl.
  split; first (apply: slh_hop_inv_put; done).
  split; first (apply: slh_hop_inv_get; rewrite /slh_service_locs; fmap_solve).
  move=> log.
  split; first (apply: slh_hop_inv_put; done).
  case: (slh_message_valid cm); last by [].
  apply: code_stable_bind.
  + case: hedged.
    * apply: (code_stable_valid emptym).
      -- by move=> l /fhas_empty.
      -- by move=> l v /fhas_empty.
    * by [].
  + move=> random.
    split; first (apply: slh_hop_inv_get; rewrite /slh_service_locs; fmap_solve).
    move=> table.
    case: (table _) => [R|]; first by [].
    apply: code_stable_bind.
    * simpl.
      do 16 move=> ?.
      split; first (apply: slh_hop_inv_put; done).
      by [].
    * by [].
Qed.

Lemma slh_hop_sign_sim hop hok hedged q_s K cm (G : raw_package) :
  ⊢ ⦃ λ '(s0,s1), slh_hop_inv hop (s0,s1) ⦄
    resolve (slh_filtered_game hedged q_s K)
      (slh_SIGN, (slh_message, 'option slh_signature)) cm
    ≈ code_link (resolve (R_slh_tcr hop hok hedged q_s K)
        (slh_SIGN, (slh_message, 'option slh_signature)) cm) G
  ⦃ λ '(x,s0) '(y,s1), x = y /\ slh_hop_inv hop (s0,s1) ⦄.
Proof.
rewrite /resolve /slh_filtered_game /R_slh_tcr /= !coerce_kleisliE.
have hv : ValidCode slh_locations [interface] (slh_sign_body hedged q_s cm).
{ rewrite /slh_sign_body /slh_randomizer.
  ssprove_valid. }
rewrite (code_link_scheme _ _ _ _ hv).
apply: r_code_stable.
exact: slh_hop_sign_stable.
Qed.

(* ------------------------------------------------------------------ *)
(** ** CHECK *)

Definition slh_hybrid (hop : slh_tcr_hop) (K : slh_filter) (bit : bool) :
    slh_filter :=
  fun keys pk cm sg =>
    K keys pk cm sg && (bit || ~~ isSome (hop_wit hop keys pk cm sg)).

Lemma slh_hop_check_known (hop : slh_tcr_hop) (hok : slh_tcr_hop_ok hop)
    (K : slh_filter) (bit : bool) candidate h :
  slh_hop_rel hop (get_heap h slh_state_loc) (get_heap h tcr_pp_loc)
    (get_heap h tcr_tgts_loc) (get_heap h tcr_tws_loc) (get_heap h tcr_rev_loc) ->
  Pr_code (code_link (slh_tcr_check hop K candidate)
    (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit)) h =
  Pr_code (slh_filtered_check (slh_hybrid hop K bit) candidate) h.
Proof.
move=> hrel.
rewrite /slh_tcr_check /slh_filtered_check.
cbn [code_link bind getSome].
rewrite !Pr_code_get.
case hs: (get_heap h slh_state_loc) => [st|]; last by [].
simpl.
rewrite !Pr_code_get.
case hd: (get_heap h slh_done_loc); first by [].
simpl.
rewrite !Pr_code_get.
rewrite !Pr_code_put.
set h1 := set_heap h slh_done_loc true.
case hacc: (slh_accept K st (get_heap h slh_log_loc) candidate); last first.
- cbn [code_link].
  rewrite /slh_accept /slh_hybrid in hacc |- *.
  rewrite andbA hacc /=.
  reflexivity.
- move: (hacc).
  rewrite /slh_accept => /andP [hacc0 hK].
  have hrel' := hrel.
  rewrite hs /= in hrel'.
  case: hrel' => hroot hp htg htw hrv.
  case hw: (hop_wit hop st.1 st.2 candidate.1 candidate.2) => [[j m]|].
  + have [t [m0 [hq hne hth]]] : exists t m0,
        [/\ qnth (hop_targets hop st.2.1 st.1) j = Some (t, m0), m != m0 &
            Th st.2.1 t m = Th st.2.1 t m0].
    { move/andP: hacc0 => [/andP [hv _] hver].
      exact: (hop_wit_ok hop hok st.1 st.2 candidate.1 candidate.2 j m hroot hv hver hw). }
    cbn [code_link].
    have hg : getm (get_heap h1 tcr_tgts_loc) j = Some (t, m0).
    { rewrite /h1 get_set_heap_neq // htg -[j]add0n qmap_from_get.
      exact: hq. }
    rewrite (@tcr_check_known (hop_cls hop) (hop_p hop) bit 'bool st.2.1 j t m0 m
      (fun b => ret b) h1).
    * by rewrite /h1 get_set_heap_neq.
    * by rewrite /h1 get_set_heap_neq.
    * exact: hg.
    * rewrite hne hth eqxx /=.
      rewrite hacc0 /slh_hybrid hK hw /=.
      rewrite andbT orbF.
      reflexivity.
  + cbn [code_link].
    rewrite hacc0 /slh_hybrid hK hw /=.
    rewrite orbT.
    reflexivity.
Qed.

Lemma slh_hop_check_stable (hop : slh_tcr_hop) (K : slh_filter) candidate :
  code_stable (slh_hop_inv hop) (slh_filtered_check K candidate).
Proof.
rewrite /slh_filtered_check.
simpl.
split; first (apply: slh_hop_inv_get; rewrite /slh_service_locs; fmap_solve).
move=> sto.
case: sto => [st|]; last by [].
simpl.
split; first (apply: slh_hop_inv_get; rewrite /slh_service_locs; fmap_solve).
move=> done.
case: done; first by [].
simpl.
split; first (apply: slh_hop_inv_get; rewrite /slh_service_locs; fmap_solve).
move=> log.
split; first (apply: slh_hop_inv_put; done).
by [].
Qed.

Lemma slh_hop_check_sim (hop : slh_tcr_hop) (hok : slh_tcr_hop_ok hop)
    (hedged : bool) (q_s : nat) (K : slh_filter) (bit : bool) candidate :
  ⊢ ⦃ λ '(s0,s1), slh_hop_inv hop (s0,s1) ⦄
    resolve (slh_filtered_game hedged q_s (slh_hybrid hop K bit))
      (slh_CHECK, (slh_message × slh_signature, 'bool)) candidate
    ≈ code_link (resolve (R_slh_tcr hop hok hedged q_s K)
        (slh_CHECK, (slh_message × slh_signature, 'bool)) candidate)
      (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit)
  ⦃ λ '(x,s0) '(y,s1), x = y /\ slh_hop_inv hop (s0,s1) ⦄.
Proof.
rewrite /resolve /slh_filtered_game /R_slh_tcr /= !coerce_kleisliE.
eapply r_pr_code_rhs.
- move=> h0 h1 hi.
  apply: (slh_hop_check_known hop hok).
  by have [_ hr] := slh_hop_invE hop h0 h1 hi.
- apply: r_code_stable.
  exact: slh_hop_check_stable.
Qed.

(* ------------------------------------------------------------------ *)
(** ** GEN *)

Definition slh_hop_ready (hop : slh_tcr_hop) keys (pk : slh_public_key)
    (h : heap) : Prop :=
  [/\ pk.2 = slh_model_root pk.1 keys, get_heap h tcr_pp_loc = Some pk.1,
      get_heap h tcr_tgts_loc = qmap_from 0 (hop_targets hop pk.1 keys),
      get_heap h tcr_tws_loc = unzip1 (hop_targets hop pk.1 keys) &
      get_heap h tcr_rev_loc = true].

Definition slh_gen_pre (po : option (bytes 16)) : precond :=
  fun '(h0, h1) =>
    [/\ heap_ignore slh_service_locs (h0, h1), get_heap h1 tcr_pp_loc = po,
        get_heap h1 tcr_tgts_loc = emptym, get_heap h1 tcr_tws_loc = [::] &
        get_heap h1 tcr_rev_loc = false].

Arguments slh_gen_pre : simpl never.

Lemma slh_gen_pre_seed pp h0 h1 :
  slh_gen_pre None (h0, h1) ->
  slh_gen_pre (Some pp) (h0, set_heap h1 tcr_pp_loc (Some pp)).
Proof.
move=> [hi hp ht hw hr].
split.
- apply: heap_ignore_set_r hi.
  by rewrite /slh_service_locs mem_domm.
- exact: get_set_heap_eq.
- by rewrite get_set_heap_neq.
- by rewrite get_set_heap_neq.
- by rewrite get_set_heap_neq.
Qed.

Lemma slh_hop_commit_ignore h0 h1 targets :
  heap_ignore slh_service_locs (h0, h1) ->
  heap_ignore slh_service_locs (h0, tcr_commit_heap h1 targets).
Proof.
elim: targets h1 => [|t ts ih] h1 hi; first exact hi.
change (heap_ignore slh_service_locs
  (h0, tcr_commit_heap (tcr_commit_step h1 t) ts)).
apply: ih.
rewrite /tcr_commit_step.
apply: heap_ignore_set_r; first by rewrite /slh_service_locs mem_domm.
apply: heap_ignore_set_r; first by rewrite /slh_service_locs mem_domm.
exact hi.
Qed.

Lemma slh_hop_store_inv hop keys pk h0 h1 :
  heap_ignore slh_service_locs (h0, h1) ->
  slh_hop_ready hop keys pk h1 ->
  slh_hop_inv hop
    (set_heap h0 slh_state_loc (Some (keys, pk)),
     set_heap h1 slh_state_loc (Some (keys, pk))).
Proof.
move=> hi [hroot hp ht hw hr].
split.
- apply: put_pre_cond_heap_ignore.
  exact hi.
- change (slh_hop_rel hop
    (get_heap (set_heap h1 slh_state_loc (Some (keys, pk))) slh_state_loc)
    (get_heap (set_heap h1 slh_state_loc (Some (keys, pk))) tcr_pp_loc)
    (get_heap (set_heap h1 slh_state_loc (Some (keys, pk))) tcr_tgts_loc)
    (get_heap (set_heap h1 slh_state_loc (Some (keys, pk))) tcr_tws_loc)
    (get_heap (set_heap h1 slh_state_loc (Some (keys, pk))) tcr_rev_loc)).
  rewrite get_set_heap_eq !get_set_heap_neq //.
Qed.

Definition slh_hop_finish (keys : shrincs_slh_secret_table) (pk : slh_public_key) :
    raw_code slh_public_key :=
  #put slh_state_loc := Some (keys, pk) ;;
  ret pk.

Lemma slh_hop_finish_sim (hop : slh_tcr_hop) keys pk :
  ⊢ ⦃ λ '(h0,h1), heap_ignore slh_service_locs (h0,h1) /\
      slh_hop_ready hop keys pk h1 ⦄
    slh_hop_finish keys pk ≈ slh_hop_finish keys pk
  ⦃ λ '(x,h0) '(y,h1), x = y /\ slh_hop_inv hop (h0,h1) ⦄.
Proof.
rewrite /slh_hop_finish.
eapply r_put_lhs with (pre := fun '(h0,h1) =>
  heap_ignore slh_service_locs (h0,h1) /\ slh_hop_ready hop keys pk h1).
eapply r_put_rhs.
apply: r_ret => h0 h1 hh.
split; first by [].
case: hh => h1e [hh ->].
case: hh => h0e [[hi hr] ->].
exact: slh_hop_store_inv hi hr.
Qed.

Lemma slh_hop_generate_sim (hop : slh_tcr_hop) (hok : slh_tcr_hop_ok hop)
    (bit : bool) keys pp :
  ⊢ ⦃ λ '(h0,h1), slh_gen_pre (Some pp) (h0,h1) ⦄
    slh_hop_finish keys (pp, slh_model_root pp keys)
    ≈ code_link
        (_ ← hop_univ hop keys ;;
         pp' ← opr tcr_reveal_op tt (fun y => ret y) ;;
         slh_hop_finish keys (pp', slh_model_root pp' keys))
        (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit)
  ⦃ λ '(x,h0) '(y,h1), x = y /\ slh_hop_inv hop (h0,h1) ⦄.
Proof.
eapply r_pr_code_rhs_state with
  (f := fun h => set_heap (tcr_commit_heap h (hop_targets hop pp keys)) tcr_rev_loc true)
  (c1' := slh_hop_finish keys (pp, slh_model_root pp keys))
  (pre' := fun '(h0,h1) => heap_ignore slh_service_locs (h0,h1) /\
    slh_hop_ready hop keys (pp, slh_model_root pp keys) h1).
- move=> h0 h1 [hi hp ht hw hr].
  rewrite code_link_bind.
  have hready : tcr_ready (hop_cls hop) (hop_p hop) pp h1 (hop_calls hop pp keys).
  { split=> //.
    - rewrite hw cat0s.
      exact: (hop_fresh hop hok pp keys).
    - rewrite hw /=.
      exact: (hop_budget hop hok pp keys). }
  have hk := hop_univ_known hop hok keys bit pp h1 (bytes 16 × bytes 16)
    (fun _ => code_link
      (pp' ← opr tcr_reveal_op tt (fun y => ret y) ;;
       slh_hop_finish keys (pp', slh_model_root pp' keys))
      (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit)) hready.
  rewrite hk.
  rewrite code_link_bind bind_assoc.
  rewrite (@tcr_reveal_known (hop_cls hop) (hop_p hop) bit _ pp
    (fun x => #put slh_state_loc := Some (keys, (x, slh_model_root x keys)) ;;
              ret (x, slh_model_root x keys))).
  + by rewrite tcr_commit_heap_seed.
  + reflexivity.
- move=> h0 h1 [hi hp ht hw hr].
  split.
  + apply: heap_ignore_set_r; first by rewrite /slh_service_locs mem_domm.
    exact: slh_hop_commit_ignore.
  + split=> //=.
    * by rewrite get_set_heap_neq // tcr_commit_heap_seed.
    * by rewrite get_set_heap_neq // (tcr_commit_heap_table _ _ hw ht).
    * by rewrite get_set_heap_neq // tcr_commit_heap_tweaks hw cat0s.
    * by rewrite get_set_heap_eq.
- exact: slh_hop_finish_sim.
Qed.

Local Opaque slh_sample_keys slh_secret_schedule slh_model_root slh_model_sign.

Lemma slh_tcr_gen_resolve (hop : slh_tcr_hop) (hok : slh_tcr_hop_ok hop)
    (hedged : bool) (q_s : nat) (K : slh_filter) :
  resolve (R_slh_tcr hop hok hedged q_s K)
    (slh_GEN, ('unit, slh_public_key)) tt = slh_tcr_gen hop.
Proof.
rewrite /resolve /R_slh_tcr /=.
rewrite coerce_kleisliE.
reflexivity.
Qed.

Lemma slh_gen_resolve (hedged : bool) (q_s : nat) (K : slh_filter) :
  resolve (slh_filtered_game hedged q_s K)
    (slh_GEN, ('unit, slh_public_key)) tt = slh_gen_body.
Proof.
rewrite /resolve /slh_filtered_game /=.
rewrite coerce_kleisliE.
reflexivity.
Qed.
