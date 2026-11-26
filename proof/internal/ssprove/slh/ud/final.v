(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.final

    The last undetectability hop of the WOTS-TW branch. The ladder ends in
    the hybrid [slh_chain_base.-1 = 15], in which the revealed chain node is a
    fresh value. The preimage and chain-collision hops need the paper's
    world in which every revealed node is the hash of a hidden uniform
    value. The hop [slh_ud_game 15] to the world [P] re-expresses the
    override entries as [Th pp t x] of hidden fresh [x].

    The static batch reduction fixes its targets before the digits are
    known, so it queries every position [0..14] of every chain, with cap
    [slh_wots_count * 35 * 15]; the 15 leg terms have cap
    [slh_wots_count * 35]. An adaptive schedule that computes bottom-layer
    FORS public keys through [EVAL] before reveal, then targets only the
    predecessor position of each positive bottom-layer digit and every
    upper-layer position, would meet the paper's [q2] bound. *)

From mathcomp Require Import reals.
From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.static_batch.
From Shrincs Require Import spec games schemes.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs.internal.ssprove.slh Require Import params bridge.model bridge.table
  games wots.classes wots.schedule wots.universe sampling.rhl_eq ud.model
  ud.games ud.tables ud.disjoint ud.loop ud.core ud.static ud.reduction
  ud.resolve ud.gen_ideal ud.perfect.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".
Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  ud_hybrid_schedule ud_block sample_seq keys_stack dBytes.

(** The schedule of the final hybrid is position-major, like the queries. *)
Lemma iota_shift n m : iota n.+1 m = [seq x.+1 | x <- iota n m].
Proof. by elim: m n => [|m ih] n //=; rewrite ih. Qed.

Lemma ud_schedule_pos_form m :
  slh_ud_schedule m = flatten [seq ud_block p.+1 | p <- iota 0 m].
Proof.
have e : slh_ud_schedule m = flatten (map ud_block (iota 1 m)) := erefl.
refine (etrans e _).
refine (f_equal flatten _).
refine (etrans (f_equal (map ud_block) (iota_shift 0 m)) _).
exact: esym (map_comp ud_block S (iota 0 m)).
Qed.

(** The number of positions queried by the last hop. *)
Definition ud_fpos : nat := 15.

(** Every position-[p] chain tweak, position-major. *)
Definition ud_ftweaks : seq tweak :=
  flatten [seq [seq slh_wots_hash_tweak ai.1 ai.2 p | ai <- ud_chains]
    | p <- iota 0 ud_fpos].

Definition ud_fqueries : seq (option tweak) := [seq Some t | t <- ud_ftweaks].

Definition ud_fcap : nat := size ud_chains * ud_fpos.

Lemma ud_ftweaks_class : all slh_wots_chain_class ud_ftweaks.
Proof.
apply/allP => t /flatten_mapP [p hp] /mapP [ai _ ->].
rewrite /slh_wots_chain_class slh_wots_hash_tweak_class andTb.
apply/hasP; exists p => //.
Qed.

Lemma ud_fpos_lt p : p \in iota 0 ud_fpos -> p < 256.
Proof.
rewrite mem_iota add0n => /andP [_ h].
exact: ltn_trans h (isT : ud_fpos < 256).
Qed.

Lemma ud_ftweak_inj p p' a i b j :
  p \in iota 0 ud_fpos -> p' \in iota 0 ud_fpos ->
  (a, i) \in ud_chains -> (b, j) \in ud_chains ->
  slh_wots_hash_tweak a i p = slh_wots_hash_tweak b j p' ->
  [/\ p = p', a = b & i = j].
Proof.
move=> hp hp' ha hb he.
have [ha1 ha2] := ud_chains_in _ _ ha.
have [hb1 hb2] := ud_chains_in _ _ hb.
have hc : forall k, k < slh_chain_count -> k < 256.
{ move=> k hk; exact: ltn_trans hk slh_chain_count_lt. }
have [-> -> ->] := wots_tweak_inj (slh_wots_keys_wf _ ha1) (slh_wots_keys_wf _ hb1)
  (hc _ ha2) (hc _ hb2) (ud_fpos_lt _ hp) (ud_fpos_lt _ hp') he.
by [].
Qed.

Arguments ud_ftweak_inj {p p' a i b j} _ _ _ _ _.

Lemma ud_ftweaks_uniq : uniq ud_ftweaks.
Proof.
rewrite /ud_ftweaks.
apply: uniq_flatten_map; first exact: iota_uniq.
- move=> p hp.
  exact: (ud_queries_uniq p (ud_fpos_lt _ hp)).
- move=> p p' e hp hp' he he'.
  move/mapP: he => [[a i] ha he1].
  move/mapP: he' => [[b j] hb he2].
  have hh : slh_wots_hash_tweak a i p = slh_wots_hash_tweak b j p' :=
    etrans (esym he1) he2.
  by case: (ud_ftweak_inj hp hp' ha hb hh).
Qed.

Lemma size_flatten_const {A B : Type} (f : A -> seq B) (l : seq A) n :
  (forall x, size (f x) = n) ->
  size (flatten [seq f x | x <- l]) = size l * n.
Proof.
move=> hf.
elim: l => [|x l ih] //=.
by rewrite size_cat hf ih mulSn.
Qed.

Lemma size_ud_ftweaks : size ud_ftweaks = ud_fcap.
Proof.
have h := size_flatten_const
  (fun p => [seq slh_wots_hash_tweak ai.1 ai.2 p | ai <- ud_chains])
  (iota 0 ud_fpos) (size ud_chains) (fun x => size_map _ _).
refine (etrans h _).
rewrite size_iota.
exact: mulnC.
Qed.

Lemma pmap_some_map (l : seq tweak) : pmap id [seq Some t | t <- l] = l.
Proof. by elim: l => [|x l ih] //=; rewrite ih. Qed.

Lemma count_isSome_some_map (l : seq tweak) :
  count isSome [seq Some t | t <- l] = size l.
Proof. by elim: l => [|x l ih] //=; rewrite ih. Qed.

Lemma ud_fqueries_pmap : pmap id ud_fqueries = ud_ftweaks.
Proof. exact: pmap_some_map. Qed.

Lemma ud_fqueries_class : all slh_wots_chain_class (pmap id ud_fqueries).
Proof. by rewrite ud_fqueries_pmap; exact: ud_ftweaks_class. Qed.

Lemma ud_fqueries_uniq : uniq ([::] ++ pmap id ud_fqueries).
Proof. by rewrite cat0s ud_fqueries_pmap; exact: ud_ftweaks_uniq. Qed.

Lemma count_isSome_fqueries : count isSome ud_fqueries = ud_fcap.
Proof.
rewrite /ud_fqueries.
rewrite (count_isSome_some_map ud_ftweaks).
exact: size_ud_ftweaks.
Qed.

Lemma size_fqueries : size ud_fqueries = ud_fcap.
Proof.
rewrite /ud_fqueries size_map.
exact: size_ud_ftweaks.
Qed.

Lemma ud_fqueries_budget :
  size ([::] : seq tweak) + count isSome ud_fqueries <= ud_fcap.
Proof.
have h := count_isSome_fqueries.
rewrite /= add0n h.
exact: leqnn.
Qed.

Lemma size_ud_schedule_fpos : size (slh_ud_schedule ud_fpos) = ud_fcap.
Proof.
rewrite ud_schedule_pos_form.
have h := size_flatten_const (fun p => ud_block p.+1) (iota 0 ud_fpos)
  (size ud_chains) (fun x => size_ud_block x.+1).
refine (etrans h _).
rewrite size_iota.
exact: mulnC.
Qed.

Local Opaque slh_ud_schedule.

(* ------------------------------------------------------------------ *)
(** ** The static batch, the world [P] and the reduction *)

Definition ud_fG (b : bool) :=
  G_batch_ud shrincs_thf slh_wots_chain_class ud_fcap ud_pin ud_fqueries b.

Lemma ud_pin_fclass : ~~ slh_wots_chain_class ud_pin.1.
Proof. by []. Qed.

(** The override answers of the world: the hashes of the hidden samples in
    the real world [P], the samples themselves in the ideal one. *)
Definition ud_fans (b : bool) (pp : bytes 16) (xs : seq (bytes 16)) :
    seq (bytes 16) :=
  if b then ud_answers true pp ud_fqueries xs else xs.

Definition ud_fkeys (b : bool) (pp : bytes 16) (xs : seq (bytes 16))
    (keys0 : shrincs_slh_secret_table) : shrincs_slh_secret_table :=
  keys_stack (slh_ud_schedule ud_fpos) (ud_fans b pp xs) keys0.

Definition ud_fk (pp : bytes 16) (keys : shrincs_slh_secret_table) :
    raw_code slh_public_key :=
  #put slh_state_loc := Some (keys, (pp, ud_root ud_fpos (ud_lookup keys) keys pp)) ;;
  ret (pp, ud_root ud_fpos (ud_lookup keys) keys pp).

(** Generation of the world [P]: the revealed nodes are hashes of hidden
    fresh values (real) or fresh values (ideal, which is the last hybrid). *)
Definition slh_p_gen_body (b : bool) : raw_code slh_public_key :=
  st ← get slh_state_loc ;;
  #assert ~~ isSome st ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  pp ← dBytes 16 ;;
  xs ← sample_seq (dBytes 16) ud_fcap ;;
  keys0 ← slh_sample_keys slh_secret_schedule ;;
  ud_fk pp (ud_fkeys b pp xs keys0).

Definition slh_final_red_gen : raw_code slh_public_key :=
  st ← get slh_state_loc ;;
  #assert ~~ isSome st ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  out ← call [ batch_gen ] : { 'unit ~> batch_output shrincs_thf } tt ;;
  keys0 ← slh_sample_keys slh_secret_schedule ;;
  ud_fk out.1 (keys_stack (slh_ud_schedule ud_fpos) out.2 keys0).

Definition slh_p_game (hedged : bool) (q_s : nat) (b : bool)
    (V : slh_view_filter) : game slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_p_gen_body b };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_ud_sign_body ud_fpos hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_ud_check ud_fpos V c }
].
ssprove_valid.
all: unfold slh_p_gen_body, ud_fk, slh_ud_sign_body, slh_ud_sign_rest,
  slh_ud_check, slh_ud_check_rest, slh_randomizer.
all: ssprove_valid.
all: first [exact: slh_sample_keys_valid | typeclasses eauto].
Defined.

Definition R_slh_final (hedged : bool) (q_s : nat) (V : slh_view_filter) :
    package (I_batch_ud shrincs_thf) slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_final_red_gen };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_ud_sign_body ud_fpos hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_ud_check ud_fpos V c }
].
ssprove_valid.
all: unfold slh_final_red_gen, ud_fk, slh_ud_sign_body, slh_ud_sign_rest,
  slh_ud_check, slh_ud_check_rest, slh_randomizer.
all: ssprove_valid.
all: first [exact: slh_sample_keys_valid | typeclasses eauto].
Defined.

Lemma slh_p_game_gen hedged q_s b V :
  resolve (slh_p_game hedged q_s b V)
    (slh_GEN, ('unit, slh_public_key)) tt = slh_p_gen_body b.
Proof. by rewrite /resolve /slh_p_game /= coerce_kleisliE. Qed.

Lemma slh_p_game_sign hedged q_s b V cm :
  resolve (slh_p_game hedged q_s b V)
    (slh_SIGN, (slh_message, 'option slh_signature)) cm =
  slh_ud_sign_body ud_fpos hedged q_s cm.
Proof. by rewrite /resolve /slh_p_game /= coerce_kleisliE. Qed.

Lemma slh_p_game_check hedged q_s b V c :
  resolve (slh_p_game hedged q_s b V)
    (slh_CHECK, (slh_message × slh_signature, 'bool)) c = slh_ud_check ud_fpos V c.
Proof. by rewrite /resolve /slh_p_game /= coerce_kleisliE. Qed.

Lemma R_slh_final_gen hedged q_s V :
  resolve (R_slh_final hedged q_s V)
    (slh_GEN, ('unit, slh_public_key)) tt = slh_final_red_gen.
Proof. by rewrite /resolve /R_slh_final /= coerce_kleisliE. Qed.

Lemma R_slh_final_sign hedged q_s V cm :
  resolve (R_slh_final hedged q_s V)
    (slh_SIGN, (slh_message, 'option slh_signature)) cm =
  slh_ud_sign_body ud_fpos hedged q_s cm.
Proof. by rewrite /resolve /R_slh_final /= coerce_kleisliE. Qed.

Lemma R_slh_final_check hedged q_s V c :
  resolve (R_slh_final hedged q_s V)
    (slh_CHECK, (slh_message × slh_signature, 'bool)) c = slh_ud_check ud_fpos V c.
Proof. by rewrite /resolve /R_slh_final /= coerce_kleisliE. Qed.

Lemma ud_fbatch_gen_link b :
  code_link (call [ batch_gen ] : { 'unit ~> batch_output shrincs_thf } tt)
    (val (ud_fG b)) =
  (done ← get batch_done_loc ;;
   #assert ~~ done ;;
   #assert ~~ slh_wots_chain_class ud_pin.1 ;;
   ppo ← get (ud_pp_loc shrincs_thf) ;;
   pp ← match ppo with
        | Some pp => ret pp
        | None => pp ← th_dPP shrincs_thf ;;
                  #put (ud_pp_loc shrincs_thf) := Some pp ;; ret pp
        end ;;
   ys ← batch_loop shrincs_thf
     (batch_ud_local shrincs_thf slh_wots_chain_class ud_fcap b pp)
     ud_fqueries ;;
   #put ud_rev_loc := true ;;
   #put batch_done_loc := true ;;
   ret (pp, ys)).
Proof.
rewrite /ud_fG.
cbn [code_link].
rewrite bind_ret.
rewrite /resolve /G_batch_ud /= coerce_kleisliE.
reflexivity.
Qed.

Lemma ud_fans_answers b pp xs :
  size xs = ud_fcap -> ud_answers b pp ud_fqueries xs = ud_fans b pp xs.
Proof.
case: b => /= hsz.
- reflexivity.
- apply: ud_answers_ideal.
  by rewrite hsz size_fqueries.
Qed.

Local Opaque ud_root ud_lookup.

Lemma slh_final_gen b :
  ⊢ ⦃ ud_inv ⦄
    slh_p_gen_body b
  ≈ code_link slh_final_red_gen (val (ud_fG b))
  ⦃ λ '(x, h0) '(y, h1), x = y /\ ud_inv (h0, h1) ⦄.
Proof.
unfold slh_p_gen_body, slh_final_red_gen.
rewrite code_link_getr'.
have hsync : ProvenBy (syncs slh_state_loc) ud_inv.
{ move=> [h0 h1] hi.
  apply: (ud_inv_get slh_state_loc _ h0 h1 hi).
  by rewrite /ud_service_locs /batch_ud_locs; fmap_solve. }
eapply rpre_weaken_rule with (pre := fun '(s0, s1) => ud_inv (s0, s1));
  last by move=> h0 h1 hpre.
eapply (@r_get_vs_get_remember_rhs _ _ _ _ _ _ _ hsync).
move=> sto.
case: sto => [st|].
- apply: r_fail.
- rewrite code_link_assertD.
  apply: r_assertD_same => e.
  rewrite code_link_getr'.
  have hd_sync : ProvenBy (syncs slh_done_loc)
      (ud_inv ⋊ rem_rhs slh_state_loc None).
  { move=> [h0 h1] [hi _].
    apply: (ud_inv_get slh_done_loc _ h0 h1 hi).
    by rewrite /ud_service_locs /batch_ud_locs; fmap_solve. }
  eapply (@r_get_vs_get_remember_rhs _ _ _ _ _ _ _ hd_sync).
  move=> done.
  case: done.
  + apply: r_fail.
  + rewrite code_link_assertD.
    apply: r_assertD_same => e'.
    rewrite code_link_bind ud_fbatch_gen_link.
    eapply (r_get_bind_rhs batch_done_loc false).
    * move=> h0 h1 [[[hi hs] hd]].
      move=> _.
      move: hs hd.
      rewrite /rel_app /rem_rhs /=.
      move=> hs hd.
      rewrite hd in hs.
      by case: hs.
    * eapply r_bind_assertD_rhs.
      -- move=> h0 h1 _.
         exact: ud_pin_fclass.
      -- move=> _.
         eapply (r_get_bind_rhs (ud_pp_loc shrincs_thf) None).
         ++ move=> h0 h1 [[[hi hs] hd] hdn].
            move: hs hd hdn.
            rewrite /rel_app /rem_rhs /=.
            move=> hs hd hdn.
            rewrite hd in hs.
            by case: hs => _ ->.
         ++ eapply rhl_assoc_r.
            eapply rhl_assoc_r.
            eapply (@r_scheme_bind (bytes 16) slh_public_key (dBytes 16));
              first exact: sample_bytes_valid.
            move=> pp.
            eapply r_put_bind_rhs with (pre' := fun '(h0, h1) =>
              [/\ heap_ignore ud_service_locs (h0, h1),
                  get_heap h1 slh_state_loc = None,
                  get_heap h1 ud_rev_loc = false &
                  get_heap h1 (ud_tws_loc shrincs_thf) = [::]]).
            ** move=> h0 h1 [[[hi hs] hd] _].
               move: hs hd.
               rewrite /rel_app /rem_rhs /=.
               move=> hs hd.
               rewrite hd in hs.
               case: hs => _ _ hr ht.
               split.
               --- apply: heap_ignore_set_r hi.
                   by rewrite /ud_service_locs /batch_ud_locs;
                     apply: fhas_in; fmap_solve.
               --- by rewrite get_set_heap_neq.
               --- by rewrite get_set_heap_neq.
               --- by rewrite get_set_heap_neq.
            ** apply: rhl_ret_r.
               eapply rhl_assoc_r.
               have hloop := ud_loop_sampling slh_wots_chain_class ud_service_locs
                 ud_service_tws ud_fcap b pp ud_fqueries [::]
                 ud_fqueries_class ud_fqueries_uniq ud_fqueries_budget.
               rewrite size_fqueries in hloop.
               eapply r_bind.
               --- eapply rpre_weaken_rule; first exact: hloop.
                   by move=> h0 h1 [hi hd hr ht].
               --- move=> xs ys.
                   apply: rpre_hypothesis_rule => h0 h1 [hp [hsz hy]].
                   have hys : ys = ud_fans b pp xs := etrans hy (ud_fans_answers b pp xs hsz).
                   rewrite hys.
                   eapply rpre_weaken_rule with (pre := fun '(a0, a1) =>
                     heap_ignore ud_service_locs (a0, a1)); last first.
                   { move=> a0 a1 [e0 e1].
                     move: hp => [hi _].
                     rewrite /= in e0 e1.
                     rewrite e0 e1.
                     exact: hi. }
                   eapply r_put2_bind_rhs with (pre' := fun '(a0, a1) =>
                     heap_ignore ud_service_locs (a0, a1)).
                   +++ move=> a0 a1 hi.
                       apply: heap_ignore_set_r; first exact: ud_service_done.
                       apply: heap_ignore_set_r; first exact: ud_service_rev.
                       exact: hi.
                   +++ apply: rhl_ret_r.
                       rewrite code_link_bind.
                       rewrite (code_link_scheme _ _ _ _
                         (slh_sample_keys_valid emptym [interface]
                           slh_secret_schedule)).
                       eapply (@r_scheme_bind shrincs_slh_secret_table
                         slh_public_key (slh_sample_keys slh_secret_schedule));
                         first exact: slh_sample_keys_valid.
                       move=> keys0.
                       rewrite code_link_putr'.
                       rewrite /ud_fk /ud_fkeys /=.
                       apply: r_put_vs_put.
                       apply: r_ret => h0' h1' hi.
                       split; first reflexivity.
                       move: hi; rewrite /set_lhs /set_rhs /=.
                       move=> [s1 [[s0 [hi' e0]] e1]].
                       rewrite e0 e1.
                       apply: ud_inv_some.
                       { apply: heap_ignore_set_both _ hi'.
                         by rewrite /ud_service_locs /batch_ud_locs; fmap_solve. }
                       { exact: get_set_heap_eq. }
Unshelve.
all: exact: (nat : choiceType).
Qed.

(* ------------------------------------------------------------------ *)
(** ** The ideal world is the last hybrid *)

(** Sampling a table over an appended schedule samples the second part
    first and stacks it over the table of the first part. *)
Lemma ud_split_keys (A B : seq shrincs_slh_secret_address) :
  (forall a, a \in A -> a \notin B) ->
  slh_sample_keys (A ++ B) =
  (ksA ← sample_seq (dBytes 16) (size A) ;;
   ksB ← sample_seq (dBytes 16) (size B) ;;
   ret (keys_stack B ksB (keys_stack A ksA emptym))).
Proof.
move=> hd.
rewrite (slh_sample_keys_cat A B).
rewrite (slh_sample_keys_nil_tail B).
have ec : forall ksA ksB,
  keys_stack A ksA (keys_stack B ksB emptym) =
  keys_stack B ksB (keys_stack A ksA emptym).
{ move=> ksA ksB.
  symmetry.
  exact: keys_stack_comm A B ksA ksB emptym hd. }
apply: bind_congr => ksA.
rewrite (bind_ret_bind (sample_seq (dBytes 16) (size B))
  (fun ks => keys_stack B ks emptym)
  (fun tB => ret (keys_stack A ksA tB))).
apply: bind_congr => ksB.
cbv beta.
congr (ret _).
exact: ec ksA ksB.
Qed.

Lemma ud_split_core (A B : seq shrincs_slh_secret_address) :
  (forall a, a \in A -> a \notin B) ->
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    slh_sample_keys (A ++ B)
  ≈ (xs ← sample_seq (dBytes 16) (size B) ;;
     keys0 ← slh_sample_keys A ;;
     ret (keys_stack B xs keys0))
  ⦃ eq ⦄.
Proof.
move=> hd.
apply: (rhl_eq_l _ _ _ _ _ (ud_split_keys A B hd)).
have eL : (xs ← sample_seq (dBytes 16) (size B) ;;
     keys0 ← slh_sample_keys A ;;
     ret (keys_stack B xs keys0)) =
   (xs ← sample_seq (dBytes 16) (size B) ;;
    ksA ← sample_seq (dBytes 16) (size A) ;;
    ret (keys_stack B xs (keys_stack A ksA emptym))).
{ apply: bind_congr => xs.
  refine (eq_trans (bind_head_eq _ _
    (fun keys0 => ret (keys_stack B xs keys0))
    (slh_sample_keys_nil_tail A)) _).
  exact: (bind_ret_bind (sample_seq (dBytes 16) (size A))
    (fun ks => keys_stack A ks emptym)
    (fun keys0 => ret (keys_stack B xs keys0))). }
apply: (rhl_eq_r _ _ _ _ _ eL).
exact: (r_swap_scheme_scheme (sample_seq (dBytes 16) (size A))
  (sample_seq (dBytes 16) (size B))
  (fun ksA xs => ret (keys_stack B xs (keys_stack A ksA emptym)))
  (sample_seq_valid _ _ _ _) (sample_seq_valid _ _ _ _)).
Qed.

Lemma ud_fschedule_avoids a :
  a \in slh_secret_schedule -> a \notin slh_ud_schedule ud_fpos.
Proof.
move=> h.
apply/negP => hin.
have [n hb] := ud_schedule_in_block _ _ hin.
have h7 := ud_block_tag _ _ hb.
have h5 := slh_secret_schedule_tag _ h.
by rewrite h7 eqxx in h5.
Qed.

Lemma slh_ud_gen_body_fk :
  slh_ud_gen_body ud_fpos =
  (st ← get slh_state_loc ;;
   #assert ~~ isSome st ;;
   done ← get slh_done_loc ;;
   #assert ~~ done ;;
   pp ← dBytes 16 ;;
   keys ← slh_sample_keys (slh_secret_schedule ++ slh_ud_schedule ud_fpos) ;;
   ud_fk pp keys).
Proof. reflexivity. Qed.

Lemma bind3_ret {A B C D : choiceType} (S : raw_code A) (K : raw_code B)
    (F : A -> B -> C) (G : C -> raw_code D) (H : A -> B -> raw_code D) :
  (forall a b, H a b = G (F a b)) ->
  (a ← S ;; b ← K ;; H a b) =
  (c ← (a ← S ;; b ← K ;; ret (F a b)) ;; G c).
Proof.
move=> hH.
rewrite bind_assoc.
apply: bind_congr => a.
rewrite bind_assoc.
apply: bind_congr => b.
exact: hH a b.
Qed.

Lemma ud_fkeys_false pp xs keys0 :
  ud_fkeys false pp xs keys0 = keys_stack (slh_ud_schedule ud_fpos) xs keys0.
Proof. reflexivity. Qed.

Local Opaque ud_fk ud_fkeys.

Lemma ud_fsplit_bind pp :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (keys ← slh_sample_keys (slh_secret_schedule ++ slh_ud_schedule ud_fpos) ;;
     ud_fk pp keys)
  ≈ (xs ← sample_seq (dBytes 16) ud_fcap ;;
     keys0 ← slh_sample_keys slh_secret_schedule ;;
     ud_fk pp (ud_fkeys false pp xs keys0))
  ⦃ eq ⦄.
Proof.
have hd : forall a, a \in slh_secret_schedule -> a \notin slh_ud_schedule ud_fpos
  := ud_fschedule_avoids.
have h := ud_split_core _ _ hd.
rewrite size_ud_schedule_fpos in h.
have eR : (xs ← sample_seq (dBytes 16) ud_fcap ;;
     keys0 ← slh_sample_keys slh_secret_schedule ;;
     ud_fk pp (ud_fkeys false pp xs keys0)) =
   (keys ← (xs ← sample_seq (dBytes 16) ud_fcap ;;
            keys0 ← slh_sample_keys slh_secret_schedule ;;
            ret (keys_stack (slh_ud_schedule ud_fpos) xs keys0)) ;;
    ud_fk pp keys).
{ exact: (bind3_ret (sample_seq (dBytes 16) ud_fcap)
    (slh_sample_keys slh_secret_schedule)
    (fun xs keys0 => keys_stack (slh_ud_schedule ud_fpos) xs keys0)
    (ud_fk pp)
    (fun xs keys0 => ud_fk pp (ud_fkeys false pp xs keys0))
    (fun xs keys0 => f_equal (ud_fk pp) (ud_fkeys_false pp xs keys0))). }
apply: (rhl_eq_r _ _ _ _ _ eR).
eapply r_bind.
- exact: h.
- move=> a0 a1.
  apply: rpre_hypothesis_rule => h0 h1 e.
  injection e => eh ea.
  subst.
  eapply rpre_weaken_rule; first exact: rreflexivity_rule.
  move=> s0 s1 /=.
  by case=> -> ->.
Qed.

Lemma ud_fgen_false :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    slh_ud_gen_body ud_fpos
  ≈ slh_p_gen_body false
  ⦃ λ '(x, h0) '(y, h1), x = y /\ h0 = h1 ⦄.
Proof.
rewrite slh_ud_gen_body_fk /slh_p_gen_body.
eapply (rsame_head_cmd (cmd_get slh_state_loc)) => st.
apply: r_assertD_same => e.
eapply (rsame_head_cmd (cmd_get slh_done_loc)) => done.
apply: r_assertD_same => e'.
eapply (@r_scheme_bind (bytes 16) slh_public_key (dBytes 16));
  first exact: sample_bytes_valid.
move=> pp.
eapply rpost_weaken_rule; first exact: (ud_fsplit_bind pp).
by move=> [x h0] [y h1] [= -> ->].
Qed.

(* ------------------------------------------------------------------ *)
(** ** Perfect equivalence of the reduction with the world [P] *)

Lemma ud_fsign_sim hedged q_s b V cm (G : raw_package) :
  ⊢ ⦃ λ '(s0, s1), ud_inv (s0, s1) ⦄
    resolve (slh_p_game hedged q_s b V)
      (slh_SIGN, (slh_message, 'option slh_signature)) cm
    ≈ code_link (resolve (R_slh_final hedged q_s V)
        (slh_SIGN, (slh_message, 'option slh_signature)) cm) G
  ⦃ λ '(x, s0) '(y, s1), x = y /\ ud_inv (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_p_game_sign hedged q_s b V cm)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c => code_link c G)
  (R_slh_final_sign hedged q_s V cm))).
have hv : ValidCode slh_locations [interface]
    (slh_ud_sign_body ud_fpos hedged q_s cm).
{ rewrite /slh_ud_sign_body /slh_ud_sign_rest /slh_randomizer.
  ssprove_valid. }
rewrite (code_link_scheme _ _ _ _ hv).
apply: r_code_stable.
exact: ud_sign_stable.
Qed.

Lemma ud_fcheck_sim hedged q_s b V c (G : raw_package) :
  ⊢ ⦃ λ '(s0, s1), ud_inv (s0, s1) ⦄
    resolve (slh_p_game hedged q_s b V)
      (slh_CHECK, (slh_message × slh_signature, 'bool)) c
    ≈ code_link (resolve (R_slh_final hedged q_s V)
        (slh_CHECK, (slh_message × slh_signature, 'bool)) c) G
  ⦃ λ '(x, s0) '(y, s1), x = y /\ ud_inv (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_p_game_check hedged q_s b V c)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c' => code_link c' G)
  (R_slh_final_check hedged q_s V c))).
have hv : ValidCode slh_locations [interface] (slh_ud_check ud_fpos V c).
{ rewrite /slh_ud_check /slh_ud_check_rest.
  ssprove_valid. }
rewrite (code_link_scheme _ _ _ _ hv).
apply: r_code_stable.
exact: ud_check_stable.
Qed.

Lemma ud_fgen_sim hedged q_s b V :
  ⊢ ⦃ λ '(s0, s1), ud_inv (s0, s1) ⦄
    resolve (slh_p_game hedged q_s b V)
      (slh_GEN, ('unit, slh_public_key)) tt
    ≈ code_link (resolve (R_slh_final hedged q_s V)
        (slh_GEN, ('unit, slh_public_key)) tt) (val (ud_fG b))
  ⦃ λ '(x, s0) '(y, s1), x = y /\ ud_inv (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_p_game_gen hedged q_s b V)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c => code_link c (val (ud_fG b)))
  (R_slh_final_gen hedged q_s V))).
eapply rpre_weaken_rule; first exact: (slh_final_gen b).
by move=> a b' hpre.
Qed.

(** The reduction linked with the batch game is the world [P] (real) or the
    last hybrid's sampling (ideal). *)
Unset Default Goal Selector.
Lemma R_slh_final_perfect hedged q_s b V :
  perfect slh_interface (slh_p_game hedged q_s b V)
    (R_slh_final hedged q_s V ∘ ud_fG b).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ ud_inv).
- cbv beta delta [ud_inv].
  ssprove_invariant.
  cbv beta delta [ud_rel].
  by [].
- move=> id S T x hin.
  rewrite resolve_link.
  rewrite /slh_interface in hin.
  fmap_invert hin.
  + case: x.
    exact: (ud_fgen_sim hedged q_s b V).
  + exact: (ud_fsign_sim hedged q_s b V x (val (ud_fG b))).
  + exact: (ud_fcheck_sim hedged q_s b V x (val (ud_fG b))).
Qed.

Set Default Goal Selector "!".

Unset Default Goal Selector.
Lemma ud_final_last_perfect hedged q_s V :
  perfect slh_interface (slh_ud_game hedged q_s ud_fpos V)
    (slh_p_game hedged q_s false V).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (fun '(h0, h1) => h0 = h1)).
- ssprove_invariant.
- move=> id S T x hin.
  rewrite /slh_interface in hin.
  fmap_invert hin.
  + case: x.
    apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_gen hedged q_s ud_fpos V)).
    apply: (rhl_eq_r _ _ _ _ _ (slh_p_game_gen hedged q_s false V)).
    exact: ud_fgen_false.
  + apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_sign hedged q_s ud_fpos V x)).
    apply: (rhl_eq_r _ _ _ _ _ (slh_p_game_sign hedged q_s false V x)).
    eapply rpost_weaken_rule; first apply rreflexivity_rule.
    by move=> [a h0] [b h1] [= -> ->].
  + apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_check hedged q_s ud_fpos V x)).
    apply: (rhl_eq_r _ _ _ _ _ (slh_p_game_check hedged q_s false V x)).
    eapply rpost_weaken_rule; first apply rreflexivity_rule.
    by move=> [a h0] [b h1] [= -> ->].
Qed.
Set Default Goal Selector "!".

Local Transparent ud_fG.

(** The last undetectability hop: the hybrid [15] (every revealed node
    fresh) against the world [P] (every revealed node the hash of a hidden
    fresh value). The static batch reduction fixes its targets before the
    digits are known, so it queries every position of every chain, with cap
    [slh_wots_count * 35 * 15]. An adaptive schedule that computes
    bottom-layer FORS public keys through [EVAL] before reveal, then targets
    only the predecessor position of each positive bottom-layer digit and
    every upper-layer position, would meet the paper's [q2] bound. *)
Lemma slh_ud_final_advantage hedged q_s V (A : adversary slh_interface) :
  Adv (slh_p_game hedged q_s true V) (slh_ud_game hedged q_s ud_fpos V) A =
  AdvOf (SMUD_game shrincs_thf slh_wots_chain_class ud_fcap)
    ((A ∘ R_slh_final hedged q_s V)
      ∘ R_batch_ud shrincs_thf ud_pin ud_fqueries).
Proof.
rewrite (Adv_perfect_l (R_slh_final_perfect hedged q_s true V)).
rewrite (Adv_perfect_r (perfect_trans (ud_final_last_perfect hedged q_s V)
  (R_slh_final_perfect hedged q_s false V))).
rewrite Adv_reduction.
rewrite (Adv_perfect_l (R_batch_ud_real shrincs_thf slh_wots_chain_class ud_fcap
  ud_pin ud_fqueries)).
rewrite (Adv_perfect_r (R_batch_ud_ideal shrincs_thf slh_wots_chain_class ud_fcap
  ud_pin ud_fqueries)).
rewrite Adv_reduction.
reflexivity.
Qed.
