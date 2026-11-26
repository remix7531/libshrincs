(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.ptcr

    Static target-collision hops in the world [P] of the final UD hop. The
    world samples the hidden values [xs] of the override entries; a hop data
    is a target class, a pre-reveal program that commits the digit-dependent
    targets through the answers of the collision game (the reduction samples
    [xs] itself, so no hidden-sample coupling arises) and a witness extractor
    that reads the public state only. The hybrid of a filter [K] rejects the
    forgeries with a witness; the hop equates the advantage between the
    world with [K] and the world with the hybrid with the advantage against
    the collision game. *)

From mathcomp Require Import word_ssrZ word reals.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs.internal.ssprove.lib Require Import prelude chain.core
  toolkit.relational_rules toolkit.denotational_rules toolkit.sample_seq.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model
  bridge.table games ud.gen_real sampling.tcr_service sampling.kprog sampling.filter
  sampling.rhl_eq sampling.hop ud.model ud.games ud.tables ud.final ud.pre.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".
#[local] Arguments smtcr.SMTCR_game : simpl never.
Local Opaque smtcr.SMTCR_game.
Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  ud_block sample_seq keys_stack dBytes ud_root ud_lookup.

(* ------------------------------------------------------------------ *)
(** ** Hop data *)

Record slh_ptcr_hop := {
  ph_cls : tweak -> bool;
  ph_p : nat;
  ph_pin : tweak;
  ph_calls : bytes 16 -> seq (bytes 16) -> shrincs_slh_secret_table ->
    seq tcr_call;
  ph_univ : seq (bytes 16) -> shrincs_slh_secret_table -> raw_code 'unit;
  ph_wit : shrincs_slh_secret_table -> slh_public_key ->
    slh_message -> slh_signature -> option (nat * tcr_msg);
}.

Definition ph_targets (hop : slh_ptcr_hop) pp xs keys0 : seq tcr_call :=
  class_calls (ph_cls hop) (ph_calls hop pp xs keys0).

Record slh_ptcr_hop_ok (hop : slh_ptcr_hop) : Prop := {
  ph_univ_valid : forall (L : Locations) xs keys0,
    ValidCode L (smtcr.I_SMTCR shrincs_thf) (ph_univ hop xs keys0);
  ph_univ_known : forall xs keys0,
    kprog (ph_cls hop) (ph_p hop) (ph_univ hop xs keys0) (fun _ => tt)
      (fun pp => ph_calls hop pp xs keys0);
  ph_pin_class : ~~ ph_cls hop (ph_pin hop);
  ph_fresh : forall pp xs keys0, uniq (unzip1 (ph_targets hop pp xs keys0));
  ph_budget : forall pp xs keys0,
    size (ph_targets hop pp xs keys0) <= ph_p hop;
  ph_wit_ok : forall xs keys0 pk cm sg j m,
    size xs = ud_fcap ->
    slh_message_valid cm ->
    slh_dsa_verify cm.2 sg cm.1 pk.1 pk.2 ->
    ph_wit hop (ud_fkeys true pk.1 xs keys0) pk cm sg = Some (j, m) ->
    exists t m0,
      [/\ qnth (ph_targets hop pk.1 xs keys0) j = Some (t, m0), m != m0 &
          Th pk.1 t m = Th pk.1 t m0]
}.

(* ------------------------------------------------------------------ *)
(** ** Reduction *)

Definition slh_ptcr_gen (hop : slh_ptcr_hop) : raw_code slh_public_key :=
  st ← get slh_state_loc ;;
  #assert ~~ isSome st ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  _ ← opr tcr_eval_op (ph_pin hop, [::]) (fun y => ret y) ;;
  xs ← sample_seq (dBytes 16) ud_fcap ;;
  keys0 ← slh_sample_keys slh_secret_schedule ;;
  _ ← ph_univ hop xs keys0 ;;
  pp ← opr tcr_reveal_op tt (fun y => ret y) ;;
  ud_fk pp (ud_fkeys true pp xs keys0).

Definition slh_ptcr_check (hop : slh_ptcr_hop) (K : slh_filter)
    (candidate : slh_message * slh_signature) : raw_code 'bool :=
  st ← getSome slh_state_loc ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  log ← get slh_log_loc ;;
  #put slh_done_loc := true ;;
  if slh_accept K st log candidate then
    match ph_wit hop st.1 st.2 candidate.1 candidate.2 with
    | Some (j, m) => opr tcr_check_op (j, m) (fun b => ret b)
    | None => ret true
    end
  else ret false.

Definition R_slh_ptcr (hop : slh_ptcr_hop) (hok : slh_ptcr_hop_ok hop)
    (hedged : bool) (q_s : nat) (K : slh_filter) :
    package (smtcr.I_SMTCR shrincs_thf) slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_ptcr_gen hop };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_ud_sign_body ud_fpos hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_ptcr_check hop K c }
].
ssprove_valid.
all: unfold slh_ptcr_gen, ud_fk, slh_ud_sign_body, slh_ud_sign_rest,
  slh_ptcr_check, slh_randomizer.
all: ssprove_valid.
all: first [exact: slh_sample_keys_valid | exact (ph_univ_valid hop hok _ _ _)
  | typeclasses eauto].
Defined.

Definition slh_ptcr_hybrid (hop : slh_ptcr_hop) (K : slh_filter) (bit : bool) :
    slh_filter :=
  fun keys pk cm sg =>
    K keys pk cm sg && (bit || ~~ isSome (ph_wit hop keys pk cm sg)).

Lemma slh_ptcr_hybrid_true hop K : slh_ptcr_hybrid hop K true = K.
Proof.
rewrite /slh_ptcr_hybrid.
apply: boolp.funext => keys.
apply: boolp.funext => pk.
apply: boolp.funext => cm.
apply: boolp.funext => sg.
by rewrite orTb andbT.
Qed.

Lemma R_slh_ptcr_gen hop hok hedged q_s K :
  resolve (R_slh_ptcr hop hok hedged q_s K)
    (slh_GEN, ('unit, slh_public_key)) tt = slh_ptcr_gen hop.
Proof. by rewrite /resolve /R_slh_ptcr /= coerce_kleisliE. Qed.

Lemma R_slh_ptcr_sign hop hok hedged q_s K cm :
  resolve (R_slh_ptcr hop hok hedged q_s K)
    (slh_SIGN, (slh_message, 'option slh_signature)) cm =
  slh_ud_sign_body ud_fpos hedged q_s cm.
Proof. by rewrite /resolve /R_slh_ptcr /= coerce_kleisliE. Qed.

Lemma R_slh_ptcr_check hop hok hedged q_s K c :
  resolve (R_slh_ptcr hop hok hedged q_s K)
    (slh_CHECK, (slh_message × slh_signature, 'bool)) c = slh_ptcr_check hop K c.
Proof. by rewrite /resolve /R_slh_ptcr /= coerce_kleisliE. Qed.

(* ------------------------------------------------------------------ *)
(** ** Invariant *)

Definition ptcr_rel (hop : slh_ptcr_hop)
    (sto : option (shrincs_slh_secret_table * slh_public_key))
    (po : option (bytes 16)) (tg : {fmap nat -> tweak * tcr_msg})
    (tw : seq tweak) (rv : bool) : Prop :=
  match sto with
  | None => [/\ po = None, tg = emptym, tw = [::] & rv = false]
  | Some st =>
      [/\ po = Some st.2.1, rv = true &
          exists xs keys0,
            [/\ size xs = ud_fcap, st.1 = ud_fkeys true st.2.1 xs keys0,
                tg = qmap_from 0 (ph_targets hop st.2.1 xs keys0) &
                tw = unzip1 (ph_targets hop st.2.1 xs keys0)]]
  end.

Definition ptcr_inv (hop : slh_ptcr_hop) : precond :=
  heap_ignore slh_service_locs ⋊
  rel_app [:: (rhs, slh_state_loc); (rhs, tcr_pp_loc); (rhs, tcr_tgts_loc);
    (rhs, tcr_tws_loc); (rhs, tcr_rev_loc)] (ptcr_rel hop).

Arguments ptcr_inv : simpl never.
Arguments ptcr_rel : simpl never.

Lemma ptcr_invE hop h0 h1 :
  ptcr_inv hop (h0, h1) ->
  heap_ignore slh_service_locs (h0, h1) /\
  ptcr_rel hop (get_heap h1 slh_state_loc) (get_heap h1 tcr_pp_loc)
    (get_heap h1 tcr_tgts_loc) (get_heap h1 tcr_tws_loc)
    (get_heap h1 tcr_rev_loc).
Proof. by move=> [h2 h3]; split. Qed.

Lemma ptcr_inv_get hop l :
  l.1 \notin domm slh_service_locs -> get_pre_cond l (ptcr_inv hop).
Proof.
move=> hl h0 h1 /ptcr_invE [he _].
exact: he l hl.
Qed.

Lemma ptcr_inv_put hop (l : Location) (v : l) :
  l.1 \notin [:: 44; 45; 46; 47; 3100] ->
  put_pre_cond l v (ptcr_inv hop).
Proof.
rewrite !inE !negb_or.
move=> /andP [h44 /andP [h45 /andP [h46 /andP [h47 hst]]]].
rewrite /ptcr_inv.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
apply: put_pre_cond_rel_app.
change (l.1 \notin [:: 3100; 44; 45; 46; 47]).
by rewrite !inE !negb_or hst h44 h45 h46 h47.
Qed.

Lemma ptcr_inv_initial hop : ptcr_inv hop (empty_heap, empty_heap).
Proof.
rewrite /ptcr_inv.
split.
- by move=> l hl.
- change (ptcr_rel hop None None emptym [::] false).
  cbv delta [ptcr_rel].
  by split.
Qed.

(* ------------------------------------------------------------------ *)
(** ** SIGN *)

Lemma ptcr_sign_stable hop hedged q_s cm :
  code_stable (ptcr_inv hop) (slh_ud_sign_body ud_fpos hedged q_s cm).
Proof.
rewrite /slh_ud_sign_body /slh_ud_sign_rest.
simpl.
split.
- apply: ptcr_inv_get; rewrite /slh_service_locs; fmap_solve.
- move=> sto.
  case: sto => [st|]; last by [].
  simpl.
  split; first (apply: ptcr_inv_get; rewrite /slh_service_locs; fmap_solve).
  move=> done.
  case: done; first by [].
  simpl.
  split; first (apply: ptcr_inv_get; rewrite /slh_service_locs; fmap_solve).
  move=> count.
  case: (count < q_s); last by [].
  simpl.
  split; first (apply: ptcr_inv_put; done).
  split; first (apply: ptcr_inv_get; rewrite /slh_service_locs; fmap_solve).
  move=> log.
  split; first (apply: ptcr_inv_put; done).
  case: (slh_message_valid cm); last by [].
  apply: code_stable_bind.
  + case: hedged.
    * apply: (code_stable_valid emptym).
      -- by move=> l /fhas_empty.
      -- by move=> l v /fhas_empty.
    * by [].
  + move=> random.
    split; first (apply: ptcr_inv_get; rewrite /slh_service_locs; fmap_solve).
    move=> table.
    case: (table _) => [R|]; first by [].
    apply: code_stable_bind.
    * simpl.
      do 16 move=> ?.
      split; first (apply: ptcr_inv_put; done).
      by [].
    * by [].
Qed.

Lemma ptcr_filtered_check_stable hop (K : slh_filter) candidate :
  code_stable (ptcr_inv hop) (slh_filtered_check K candidate).
Proof.
rewrite /slh_filtered_check.
simpl.
split; first (apply: ptcr_inv_get; rewrite /slh_service_locs; fmap_solve).
move=> sto.
case: sto => [st|]; last by [].
simpl.
split; first (apply: ptcr_inv_get; rewrite /slh_service_locs; fmap_solve).
move=> done.
case: done; first by [].
simpl.
split; first (apply: ptcr_inv_get; rewrite /slh_service_locs; fmap_solve).
move=> log.
split; first (apply: ptcr_inv_put; done).
by [].
Qed.

Lemma ptcr_sign_sim hop hok hedged q_s K cm (G : raw_package) :
  ⊢ ⦃ λ '(s0, s1), ptcr_inv hop (s0, s1) ⦄
    resolve (slh_pk_game hedged q_s true K)
      (slh_SIGN, (slh_message, 'option slh_signature)) cm
    ≈ code_link (resolve (R_slh_ptcr hop hok hedged q_s K)
        (slh_SIGN, (slh_message, 'option slh_signature)) cm) G
  ⦃ λ '(x, s0) '(y, s1), x = y /\ ptcr_inv hop (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_sign hedged q_s true K cm)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c => code_link c G)
  (R_slh_ptcr_sign hop hok hedged q_s K cm))).
have hv : ValidCode slh_locations [interface]
    (slh_ud_sign_body ud_fpos hedged q_s cm).
{ rewrite /slh_ud_sign_body /slh_ud_sign_rest /slh_randomizer.
  ssprove_valid. }
rewrite (code_link_scheme _ _ _ _ hv).
apply: r_code_stable.
exact: ptcr_sign_stable.
Qed.

(* ------------------------------------------------------------------ *)
(** ** CHECK *)

Lemma ptcr_check_known (hop : slh_ptcr_hop) (hok : slh_ptcr_hop_ok hop)
    (K : slh_filter) (bit : bool) candidate h :
  ptcr_rel hop (get_heap h slh_state_loc) (get_heap h tcr_pp_loc)
    (get_heap h tcr_tgts_loc) (get_heap h tcr_tws_loc) (get_heap h tcr_rev_loc) ->
  Pr_code (code_link (slh_ptcr_check hop K candidate)
    (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) bit)) h =
  Pr_code (slh_filtered_check (slh_ptcr_hybrid hop K bit) candidate) h.
Proof.
move=> hrel.
rewrite /slh_ptcr_check /slh_filtered_check.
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
  rewrite /slh_accept /slh_ptcr_hybrid in hacc |- *.
  rewrite andbA hacc /=.
  reflexivity.
- move: (hacc).
  rewrite /slh_accept => /andP [hacc0 hK].
  have hrel' := hrel.
  rewrite hs /ptcr_rel in hrel'.
  case: hrel' => hp hrv [xs [keys0 [hsz hkeys htg htw]]].
  case hw: (ph_wit hop st.1 st.2 candidate.1 candidate.2) => [[j m]|].
  + have [t [m0 [hq hne hth]]] : exists t m0,
        [/\ qnth (ph_targets hop st.2.1 xs keys0) j = Some (t, m0), m != m0 &
            Th st.2.1 t m = Th st.2.1 t m0].
    { move/andP: hacc0 => [/andP [hv _] hver].
      apply: (ph_wit_ok hop hok xs keys0 st.2 candidate.1 candidate.2 j m hsz hv hver).
      by rewrite -hkeys. }
    cbn [code_link].
    have hg : getm (get_heap h1 tcr_tgts_loc) j = Some (t, m0).
    { rewrite /h1 get_set_heap_neq // htg -[j]add0n qmap_from_get.
      exact: hq. }
    rewrite (@tcr_check_known (ph_cls hop) (ph_p hop) bit 'bool st.2.1 j t m0 m
      (fun b => ret b) h1).
    * by rewrite /h1 get_set_heap_neq.
    * by rewrite /h1 get_set_heap_neq.
    * exact: hg.
    * rewrite hne hth eqxx /=.
      rewrite hacc0 /slh_ptcr_hybrid hK hw /=.
      by rewrite ?andbT ?orbF.
  + cbn [code_link].
    rewrite hacc0 /slh_ptcr_hybrid hK hw /=.
    by rewrite orbT.
Qed.

Lemma ptcr_check_sim hop hok hedged q_s K bit candidate :
  ⊢ ⦃ λ '(s0, s1), ptcr_inv hop (s0, s1) ⦄
    resolve (slh_pk_game hedged q_s true (slh_ptcr_hybrid hop K bit))
      (slh_CHECK, (slh_message × slh_signature, 'bool)) candidate
    ≈ code_link (resolve (R_slh_ptcr hop hok hedged q_s K)
        (slh_CHECK, (slh_message × slh_signature, 'bool)) candidate)
      (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) bit)
  ⦃ λ '(x, s0) '(y, s1), x = y /\ ptcr_inv hop (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_check hedged q_s true _ candidate)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c' => code_link c'
  (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) bit))
  (R_slh_ptcr_check hop hok hedged q_s K candidate))).
eapply r_pr_code_rhs.
- move=> h0 h1 hi.
  apply: (ptcr_check_known hop hok).
  by have [_ hr] := ptcr_invE hop h0 h1 hi.
- apply: r_code_stable.
  exact: ptcr_filtered_check_stable.
Qed.

(* ------------------------------------------------------------------ *)
(** ** GEN *)

Lemma ptcr_store_inv hop (st : shrincs_slh_secret_table * slh_public_key)
    xs keys0 h0 h1 :
  heap_ignore slh_service_locs (h0, h1) ->
  get_heap h1 tcr_pp_loc = Some st.2.1 ->
  get_heap h1 tcr_rev_loc = true ->
  size xs = ud_fcap ->
  st.1 = ud_fkeys true st.2.1 xs keys0 ->
  get_heap h1 tcr_tgts_loc = qmap_from 0 (ph_targets hop st.2.1 xs keys0) ->
  get_heap h1 tcr_tws_loc = unzip1 (ph_targets hop st.2.1 xs keys0) ->
  ptcr_inv hop
    (set_heap h0 slh_state_loc (Some st), set_heap h1 slh_state_loc (Some st)).
Proof.
move=> hi hp hr hsz hk htg htw.
split.
- apply: put_pre_cond_heap_ignore.
  exact: hi.
- change (ptcr_rel hop
    (get_heap (set_heap h1 slh_state_loc (Some st)) slh_state_loc)
    (get_heap (set_heap h1 slh_state_loc (Some st)) tcr_pp_loc)
    (get_heap (set_heap h1 slh_state_loc (Some st)) tcr_tgts_loc)
    (get_heap (set_heap h1 slh_state_loc (Some st)) tcr_tws_loc)
    (get_heap (set_heap h1 slh_state_loc (Some st)) tcr_rev_loc)).
  rewrite get_set_heap_eq !get_set_heap_neq //.
  rewrite /ptcr_rel.
  split=> //.
  by exists xs, keys0.
Qed.

Lemma ptcr_generate_sim (hop : slh_ptcr_hop) (hok : slh_ptcr_hop_ok hop)
    (bit : bool) xs keys0 pp :
  size xs = ud_fcap ->
  ⊢ ⦃ λ '(h0, h1), slh_gen_pre (Some pp) (h0, h1) ⦄
    ud_fk pp (ud_fkeys true pp xs keys0)
    ≈ code_link
        (_ ← ph_univ hop xs keys0 ;;
         pp' ← opr tcr_reveal_op tt (fun y => ret y) ;;
         ud_fk pp' (ud_fkeys true pp' xs keys0))
        (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) bit)
  ⦃ λ '(x, h0) '(y, h1), x = y /\ ptcr_inv hop (h0, h1) ⦄.
Proof.
move=> hsz.
eapply r_pr_code_rhs_state with
  (f := fun h => set_heap (tcr_commit_heap h (ph_targets hop pp xs keys0))
    tcr_rev_loc true)
  (c1' := ud_fk pp (ud_fkeys true pp xs keys0))
  (pre' := fun '(h0, h1) => heap_ignore slh_service_locs (h0, h1) /\
    get_heap h1 tcr_pp_loc = Some pp /\ get_heap h1 tcr_rev_loc = true /\
    get_heap h1 tcr_tgts_loc = qmap_from 0 (ph_targets hop pp xs keys0) /\
    get_heap h1 tcr_tws_loc = unzip1 (ph_targets hop pp xs keys0)).
- move=> h0 h1 [hi hp ht hw hr].
  rewrite code_link_bind.
  have hready : tcr_ready (ph_cls hop) (ph_p hop) pp h1 (ph_calls hop pp xs keys0).
  { split=> //.
    - rewrite hw cat0s.
      exact: (ph_fresh hop hok pp xs keys0).
    - rewrite hw /=.
      exact: (ph_budget hop hok pp xs keys0). }
  have hk := ph_univ_known hop hok xs keys0 bit pp h1 slh_public_key
    (fun _ => code_link
      (pp' ← opr tcr_reveal_op tt (fun y => ret y) ;;
       ud_fk pp' (ud_fkeys true pp' xs keys0))
      (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) bit)) hready.
  rewrite hk.
  rewrite code_link_bind bind_assoc.
  rewrite (@tcr_reveal_known (ph_cls hop) (ph_p hop) bit _ pp
    (fun x => ud_fk x (ud_fkeys true x xs keys0))).
  + by rewrite tcr_commit_heap_seed.
  + reflexivity.
- move=> h0 h1 [hi hp ht hw hr].
  split.
  + apply: heap_ignore_set_r; first by rewrite /slh_service_locs mem_domm.
    exact: slh_hop_commit_ignore.
  + split=> //=.
    * by rewrite get_set_heap_neq // tcr_commit_heap_seed.
    * split; first by rewrite get_set_heap_eq.
      split.
      -- by rewrite get_set_heap_neq // (tcr_commit_heap_table _ _ hw ht).
      -- by rewrite get_set_heap_neq // tcr_commit_heap_tweaks hw cat0s.
- rewrite /ud_fk.
  eapply r_put_lhs with (pre := fun '(h0, h1) =>
    heap_ignore slh_service_locs (h0, h1) /\
    get_heap h1 tcr_pp_loc = Some pp /\ get_heap h1 tcr_rev_loc = true /\
    get_heap h1 tcr_tgts_loc = qmap_from 0 (ph_targets hop pp xs keys0) /\
    get_heap h1 tcr_tws_loc = unzip1 (ph_targets hop pp xs keys0)).
  eapply r_put_rhs.
  apply: r_ret => h0 h1 hh.
  split; first by [].
  case: hh => h1e [hh ->].
  case: hh => h0e [[hi [hp [hr [htg htw]]]] ->].
  exact: (ptcr_store_inv hop (_, (pp, _)) xs keys0 _ _ hi hp hr hsz _ htg htw).
Qed.

Lemma ptcr_code_link_getr {A : choiceType} (l : Location) (k : l -> raw_code A)
    (G : raw_package) :
  code_link (getr l k) G = getr l (fun x => code_link (k x) G).
Proof. reflexivity. Qed.

Unset Default Goal Selector.
Set Bullet Behavior "None".
Lemma ptcr_gen_sim (hop : slh_ptcr_hop) (hok : slh_ptcr_hop_ok hop)
    (hedged : bool) (q_s : nat) (K : slh_filter) (bit : bool) :
  ⊢ ⦃ λ '(h0, h1), ptcr_inv hop (h0, h1) ⦄
    resolve (slh_pk_game hedged q_s true (slh_ptcr_hybrid hop K bit))
      (slh_GEN, ('unit, slh_public_key)) tt
    ≈ code_link (resolve (R_slh_ptcr hop hok hedged q_s K)
        (slh_GEN, ('unit, slh_public_key)) tt)
      (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) bit)
  ⦃ λ '(x, h0) '(y, h1), x = y /\ ptcr_inv hop (h0, h1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_gen hedged q_s true _)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c => code_link c
  (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) bit))
  (R_slh_ptcr_gen hop hok hedged q_s K))).
unfold slh_p_gen_body, slh_ptcr_gen.
rewrite ptcr_code_link_getr.
have hsync : ProvenBy (syncs slh_state_loc) (ptcr_inv hop).
{ move=> [h0 h1] hi.
  apply: (ptcr_inv_get hop slh_state_loc _ h0 h1 hi).
  by rewrite /slh_service_locs; fmap_solve. }
eapply (@r_get_vs_get_remember_rhs _ _ _ _ _ _ _ hsync).
move=> sto.
case: sto => [st|].
- apply: r_fail.
rewrite code_link_assertD.
apply: r_assertD_same => e.
rewrite ptcr_code_link_getr.
have hd_sync : ProvenBy (syncs slh_done_loc)
    (ptcr_inv hop ⋊ rem_rhs slh_state_loc None).
{ move=> [h0 h1] [hi _].
  apply: (ptcr_inv_get hop slh_done_loc _ h0 h1 hi).
  by rewrite /slh_service_locs; fmap_solve. }
eapply (@r_get_vs_get_remember_rhs _ _ _ _ _ _ _ hd_sync).
move=> done.
case: done.
- apply: r_fail.
rewrite code_link_assertD.
apply: r_assertD_same => e'.
rewrite code_link_bind.
have heval : code_link (opr tcr_eval_op (ph_pin hop, [::]) (fun y => ret y))
    (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) bit) =
  resolve (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) bit)
    tcr_eval_op (ph_pin hop, [::]).
{ by rewrite /= bind_ret. }
rewrite heval (tcr_eval_lazy (ph_cls hop) (ph_p hop) bit (ph_pin hop) [::]
  (ph_pin_class hop hok)).
eapply (r_get_bind_rhs tcr_pp_loc None).
move=> h0 h1 [[hi hs] hd].
have [_ hr] := ptcr_invE hop h0 h1 hi.
change (get_heap h1 slh_state_loc = None) in hs.
rewrite hs in hr.
by case: hr.
rewrite bind_assoc.
rewrite bind_assoc.
eapply (@r_scheme_bind (bytes 16) slh_public_key (dBytes 16));
  first exact: prog_valid.
move=> pp.
eapply rpre_weaken_rule with (pre := fun '(h0, h1) => slh_gen_pre None (h0, h1));
  last first.
- move=> h0 h1 [[hi hs] hd].
  have [he hr] := ptcr_invE hop h0 h1 hi.
  change (get_heap h1 slh_state_loc = None) in hs.
  rewrite hs in hr.
  by case: hr.
eapply r_put_rhs_weak with (pre' := fun '(h0, h1) => slh_gen_pre (Some pp) (h0, h1));
  first exact: slh_gen_pre_seed.
rewrite code_link_bind.
have bret : forall (A B : choiceType) (x : A) (k : A -> raw_code B),
  bind (ret x) k = k x by [].
try rewrite bret.
rewrite (code_link_scheme _ _ _ _ (sample_seq_valid (dBytes 16) emptym [interface] ud_fcap)).
eapply r_bind; first exact: (r_sample_seq_size _ ud_fcap).
move=> xs xs'.
apply: rpre_hypothesis_rule => h0 h1 [hx [hsz hP]].
subst xs'.
eapply rpre_weaken_rule with (pre := fun '(a0, a1) =>
  slh_gen_pre (Some pp) (a0, a1)); last first.
- move=> a0 a1 [e0 e1].
  rewrite /= in e0 e1.
  by rewrite e0 e1.
rewrite code_link_bind.
try rewrite bret.
rewrite (code_link_scheme _ _ _ _
  (slh_sample_keys_valid emptym [interface] slh_secret_schedule)).
eapply (@r_scheme_bind shrincs_slh_secret_table slh_public_key
  (slh_sample_keys slh_secret_schedule)); first exact: slh_sample_keys_valid.
move=> keys0.
exact: (ptcr_generate_sim hop hok bit xs keys0 pp hsz).
Qed.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Unset Default Goal Selector.
Lemma R_slh_ptcr_perfect hop hok hedged q_s K bit :
  perfect slh_interface
    (slh_pk_game hedged q_s true (slh_ptcr_hybrid hop K bit))
    (R_slh_ptcr hop hok hedged q_s K ∘
      smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) bit).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (ptcr_inv hop)).
- cbv beta delta [ptcr_inv].
  ssprove_invariant.
  cbv beta delta [ptcr_rel].
  by [].
- move=> id S T x hin.
  rewrite resolve_link.
  rewrite /slh_interface in hin.
  fmap_invert hin.
  + case: x.
    exact: (ptcr_gen_sim hop hok hedged q_s K bit).
  + exact: (ptcr_sign_sim hop hok hedged q_s _ x
      (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) bit)).
  + exact: (ptcr_check_sim hop hok hedged q_s K bit x).
Qed.
Set Default Goal Selector "!".

(** The target-collision hop in the world [P]. *)
Lemma slh_ptcr_hop_advantage hop hok hedged q_s K (A : adversary slh_interface) :
  Adv (slh_pk_game hedged q_s true K)
    (slh_pk_game hedged q_s true (slh_ptcr_hybrid hop K false)) A =
  AdvOf (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop))
    (A ∘ R_slh_ptcr hop hok hedged q_s K).
Proof.
have e : slh_pk_game hedged q_s true K =
    slh_pk_game hedged q_s true (slh_ptcr_hybrid hop K true) :=
  f_equal (slh_pk_game hedged q_s true) (esym (slh_ptcr_hybrid_true hop K)).
rewrite e.
rewrite (Adv_perfect_l (R_slh_ptcr_perfect hop hok hedged q_s K true)).
rewrite (Adv_perfect_r (R_slh_ptcr_perfect hop hok hedged q_s K false)).
exact: Adv_reduction.
Qed.
