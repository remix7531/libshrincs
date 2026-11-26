(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.pre

    The preimage hop in the world [P] of the final UD hop. The static batch
    reduction fixes its targets before the digits are known, so it queries
    every position of every chain, with cap [slh_wots_count * 35 * 15]. The
    hidden preimage of the query at position [p] of a chain is the hidden
    value of the world [P] whose hash is the override entry at position
    [p+1]. For the chain candidate [pcand], an adaptive schedule that computes
    bottom-layer FORS public keys through [EVAL] before reveal, then targets
    only the predecessor position of each positive bottom-layer digit and
    every upper-layer position, would meet the paper's [q2] bound. *)

From mathcomp Require Import word_ssrZ word reals.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules chain.core games.static_batch games.static_pre_batch.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model bridge.table
  games wots.classes wots.schedule wots.universe sampling.rhl_eq
  sampling.tcr_service sampling.filter ud.model ud.games ud.tables ud.disjoint
  ud.loop ud.core ud.static ud.reduction ud.resolve ud.gen_ideal ud.perfect
  ud.addr_facts ud.align0 ud.final.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".
Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  ud_hybrid_schedule ud_block sample_seq keys_stack dBytes.

(** The loop invariant of the hidden-preimage sampler: the targets committed so
    far, in order, with their hidden preimages. *)
Definition pre_loop_pre (L : Locations) (po : option (bytes 16))
    (tws : seq tweak) (C : seq (tweak * tcr_msg)) : precond :=
  fun '(h0, h1) =>
    [/\ heap_ignore L (h0, h1), get_heap h1 pre_rev_loc = false,
        get_heap h1 (pre_tws_loc shrincs_thf) = tws,
        get_heap h1 (pre_tgts_loc shrincs_thf) = qmap_from 0 C
      & size C = size tws /\ get_heap h1 (pre_pp_loc shrincs_thf) = po].

Lemma pre_loop_pre_set (L : Locations)
    (hw : (pre_tws_loc shrincs_thf).1 \in domm L)
    (hg : (pre_tgts_loc shrincs_thf).1 \in domm L) po tws C t x h0 h1 :
  pre_loop_pre L po tws C (h0, h1) ->
  pre_loop_pre L po (rcons tws t) (rcons C (t, x))
    (h0, set_heap (set_heap h1 (pre_tgts_loc shrincs_thf)
      (setm (qmap_from 0 C) (size tws) (t, x)))
      (pre_tws_loc shrincs_thf) (rcons tws t)).
Proof.
move=> [hi hr ht hgt [hs hpo]].
split.
- apply: heap_ignore_set_r hw _.
  apply: heap_ignore_set_r hg _.
  exact: hi.
- by rewrite !get_set_heap_neq.
- exact: get_set_heap_eq.
- rewrite get_set_heap_neq //.
  rewrite get_set_heap_eq.
  rewrite qmap_from_rcons add0n hs.
  reflexivity.
- split; first by rewrite !size_rcons hs.
  by rewrite !get_set_heap_neq.
Qed.

Section PreLoop.
Context (cls : tweak -> bool) (L : Locations)
  (hw : (pre_tws_loc shrincs_thf).1 \in domm L)
  (hg : (pre_tgts_loc shrincs_thf).1 \in domm L).

Lemma pre_loop_sampling p pp po tl tws C :
  all cls tl -> uniq (tws ++ tl) -> size tws + size tl <= p ->
  ⊢ ⦃ fun '(h0, h1) => pre_loop_pre L po tws C (h0, h1) ⦄
    sample_seq (dBytes 16) (size tl) ≈
    batch_loop shrincs_thf (batch_pre_local shrincs_thf cls p pp)
      [seq Some t | t <- tl]
  ⦃ fun '(xs, h0) '(ys, h1) =>
      pre_loop_pre L po (tws ++ tl) (C ++ zip tl [seq tval x | x <- xs]) (h0, h1) /\
      size xs = size tl /\
      ys = ud_answers true pp [seq Some t | t <- tl] xs ⦄.
Proof.
remember (dBytes 16) as dn eqn:hdn.
elim: tl tws C => [|t tl ih] tws C.
- move=> hcl hu hc.
  cbn [size sample_seq batch_loop map].
  apply r_ret => h0 h1 hp.
  by rewrite !cats0.
- cbn [size sample_seq batch_loop map].
  move=> /andP [hcl hcls] hu hc.
  have ht : t \notin tws.
  { move: hu; rewrite cat_uniq => /and3P [_ /hasPn hd _].
    exact: hd t (mem_head _ _). }
  have hc' : size tws < p.
  { have h1 : size tws < size tws + (size tl).+1.
    { by rewrite addnS ltnS leq_addr. }
    exact: leq_trans h1 hc. }
  rewrite /batch_pre_local.
  eapply r_bind_assertD_rhs; first by [].
  move=> _.
  eapply (r_get_bind_rhs pre_rev_loc false);
    first by move=> h0 h1 [_ hr _ _ _].
  cbv beta iota.
  eapply r_bind_assertD_rhs; first by [].
  move=> _.
  eapply (r_get_bind_rhs (pre_tws_loc shrincs_thf) tws);
    first by move=> h0 h1 [_ _ htw _ _].
  cbv beta iota.
  eapply r_bind_assertD_rhs; first by [].
  move=> _.
  eapply r_bind_assertD_rhs; first by [].
  move=> _.
  rewrite bind_assoc.
  have hs : forall (D : choiceType)
      (k : th_M shrincs_thf -> raw_code D),
    (x ← th_dM shrincs_thf ;; k x) = (n ← dn ;; k (tval n)).
  { move=> D k.
    rewrite hdn.
    change ((x ← (n ← dBytes 16 ;; ret (tval n)) ;; k x) =
      (n ← dBytes 16 ;; k (tval n))).
    by rewrite bind_assoc. }
  rewrite hs.
  clear hs.
  eapply r_scheme_bind; first exact: prog_valid.
  move=> x.
  eapply (r_get_bind_rhs (pre_tgts_loc shrincs_thf)
    (qmap_from 0 C : pre_tgts_loc shrincs_thf));
    first by move=> h0 h1 [_ _ _ hgt _].
  cbv beta iota.
  eapply r_put2_bind_rhs with (pre' := fun '(h0, h1) =>
    pre_loop_pre L po (rcons tws t) (rcons C (t, tval x)) (h0, h1)).
  { move=> h0 h1 hp.
    exact: pre_loop_pre_set hw hg _ _ _ _ _ _ _ hp. }
  cbn [bind].
  eapply r_bind.
  + eapply (ih (rcons tws t) (rcons C (t, tval x)));
      first exact: hcls.
    * by move: hu; rewrite -cat_rcons.
    * move: hc; rewrite size_rcons.
      by rewrite addSn addnS.
  + move=> xs ys.
    apply r_ret => h0 h1 [hp [hs hy]].
    split.
    * by move: hp; rewrite !cat_rcons /=.
    * split; first by rewrite /= hs.
      by rewrite /= hy.
Qed.

End PreLoop.

(* ------------------------------------------------------------------ *)
(** ** The schedule of the final hybrid is duplicate free *)

Local Transparent ud_block.
Lemma ud_block_uniq n : uniq (ud_block n).
Proof.
rewrite /ud_block.
have inj : {in ud_chains &, injective
    (fun ai : shrincs_slh_coord * nat => ud_address ai.1 ai.2 n)}.
{ move=> [a i] [b j] _ _ /= he.
  have := ud_address_inj a i n b j n he.
  by case=> -> [-> _]. }
rewrite (map_inj_in_uniq inj).
exact: ud_chains_uniq.
Qed.
Local Opaque ud_block.

Lemma ud_schedule_uniq m : uniq (slh_ud_schedule m).
Proof.
elim: m => [|m ih].
- by rewrite slh_ud_schedule_zero.
- rewrite slh_ud_schedule_succ cat_uniq ih ud_block_uniq !andbT.
  apply/hasPn => a hb.
  apply/negP => ha.
  have h1 := slh_ud_schedule_pos _ _ ha.
  have h2 := ud_block_pos _ _ hb.
  move/andP: h1 => [_ h1].
  rewrite h2 in h1.
  by rewrite ltnn in h1.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The world [P] with a filter that reads the keys *)

Definition slh_pk_game (hedged : bool) (q_s : nat) (b : bool) (K : slh_filter) :
    game slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_p_gen_body b };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_ud_sign_body ud_fpos hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_filtered_check K c }
].
ssprove_valid.
all: unfold slh_p_gen_body, ud_fk, slh_ud_sign_body, slh_ud_sign_rest,
  slh_filtered_check, slh_randomizer.
all: ssprove_valid.
all: first [exact: slh_sample_keys_valid | typeclasses eauto].
Defined.

(** The challenge of the target [j]: the hash address of the override entry
    and the chain tweak of the batch. *)
Definition ud_fa (j : nat) : shrincs_slh_secret_address :=
  nth (ud_address (0, 0, 0) 0 0) (slh_ud_schedule ud_fpos) j.

Definition ud_ft (j : nat) : tweak :=
  nth (slh_wots_pk_tweak (0, 0, 0)) ud_ftweaks j.

(** A candidate preimage extractor: the index of a target and a message. *)
Definition slh_pre_cand : Type :=
  shrincs_slh_secret_table -> slh_public_key -> slh_message -> slh_signature ->
  option (nat * tcr_msg).

(** The candidate is a preimage of the override entry of its target. *)
Definition slh_pre_wit (cand : slh_pre_cand) : slh_pre_cand :=
  fun keys pk cm sg =>
    match cand keys pk cm sg with
    | Some (j, m) =>
        if (j < ud_fcap) && (getm keys (ud_fa j) == Some (Th pk.1 (ud_ft j) m))
        then Some (j, m) else None
    | None => None
    end.

Definition slh_pre_hybrid (cand : slh_pre_cand) (K : slh_filter) (bit : bool) :
    slh_filter :=
  fun keys pk cm sg =>
    K keys pk cm sg && (bit || ~~ isSome (slh_pre_wit cand keys pk cm sg)).

Definition slh_pre_check (cand : slh_pre_cand) (K : slh_filter)
    (candidate : slh_message * slh_signature) : raw_code 'bool :=
  st ← getSome slh_state_loc ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  log ← get slh_log_loc ;;
  #put slh_done_loc := true ;;
  if slh_accept K st log candidate then
    match slh_pre_wit cand st.1 st.2 candidate.1 candidate.2 with
    | Some (j, m) =>
        call [ batch_check ] : { 'nat × th_M shrincs_thf ~> 'bool } (j, m)
    | None => ret true
    end
  else ret false.

Definition R_slh_pre (cand : slh_pre_cand) (hedged : bool) (q_s : nat)
    (K : slh_filter) : package (I_batch_pre shrincs_thf) slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_final_red_gen };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_ud_sign_body ud_fpos hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_pre_check cand K c }
].
ssprove_valid.
all: unfold slh_final_red_gen, ud_fk, slh_ud_sign_body, slh_ud_sign_rest,
  slh_pre_check, slh_randomizer.
all: ssprove_valid.
all: first [exact: slh_sample_keys_valid | typeclasses eauto].
Defined.

(* ------------------------------------------------------------------ *)
(** ** The relational invariant *)

Definition pre_service_locs : Locations := batch_pre_locs shrincs_thf.

Definition pre_rel
    (sto : option (shrincs_slh_secret_table * slh_public_key))
    (bd : bool) (po : option (bytes 16))
    (tg : {fmap nat -> (tweak * tcr_msg)}) (tw : seq tweak) (rv : bool) : Prop :=
  match sto with
  | None => [/\ bd = false, po = None, tg = emptym, tw = [::] & rv = false]
  | Some st =>
      [/\ po = Some st.2.1, tw = ud_ftweaks, rv = true &
          exists xs keys0,
            [/\ size xs = ud_fcap,
                tg = qmap_from 0 (zip ud_ftweaks [seq tval x | x <- xs]) &
                st.1 = ud_fkeys true st.2.1 xs keys0]]
  end.

Definition pre_inv : precond :=
  heap_ignore pre_service_locs ⋊
  rel_app [:: (rhs, slh_state_loc); (rhs, batch_done_loc);
    (rhs, pre_pp_loc shrincs_thf); (rhs, pre_tgts_loc shrincs_thf);
    (rhs, pre_tws_loc shrincs_thf); (rhs, pre_rev_loc)] pre_rel.

Lemma pre_inv_get l : l.1 \notin domm pre_service_locs -> get_pre_cond l pre_inv.
Proof. move=> hl h0 h1 [he _]. exact: he l hl. Qed.

Lemma pre_inv_put (l : Location) (v : l) :
  l.1 \notin [:: 3100; 1100; 54; 55; 56; 57] ->
  put_pre_cond l v pre_inv.
Proof.
move=> hl.
rewrite /pre_inv.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
apply: put_pre_cond_rel_app.
exact: hl.
Qed.

Lemma pre_inv_initial : pre_inv (empty_heap, empty_heap).
Proof.
rewrite /pre_inv.
split.
- by move=> l hl.
- change (pre_rel None false None emptym [::] false).
  cbv delta [pre_rel].
  by split.
Qed.

(* ------------------------------------------------------------------ *)
(** ** CHECK *)

Section PreCheck.
Context (pin : th_T shrincs_thf * th_M shrincs_thf)
  (ts : seq (option (th_T shrincs_thf))) (cap : nat) (cls : tweak -> bool) (b : bool).

Local Abbreviation G := (G_batch_pre shrincs_thf cls cap pin ts b).

Lemma pre_batch_check_known (D : choiceType) pp j t x m
    (k : bool -> raw_code D) h :
  get_heap h pre_rev_loc = true ->
  getm (get_heap h (pre_tgts_loc shrincs_thf)) j = Some (t, x) ->
  get_heap h (pre_pp_loc shrincs_thf) = Some pp ->
  Pr_code (bind (resolve G (batch_check, ('nat × th_M shrincs_thf, 'bool)) (j, m)) k) h =
  Pr_code (k (b && (Th pp t m == Th pp t x))) h.
Proof.
move=> hr ht hp.
rewrite /resolve /G_batch_pre /= coerce_kleisliE.
rewrite /batch_pre_check.
cbn [bind].
rewrite Pr_code_get hr /=.
case: b => /=; last reflexivity.
by rewrite Pr_code_get ht /= Pr_code_get hp /=.
Qed.

End PreCheck.

(* ------------------------------------------------------------------ *)
(** ** Reading the targets back *)

Lemma qnth_zip (A B : Type) (a0 : A) (b0 : B) (la : seq A) (lb : seq B) i :
  size la = size lb -> i < size la ->
  qnth (zip la lb) i = Some (nth a0 la i, nth b0 lb i).
Proof.
elim: la lb i => [|a la ih] [|b lb] i //= [hs] hi.
case: i hi => [|i] hi //=.
by rewrite /qnth /= -/(qnth _ _) (ih lb i hs hi).
Qed.

Lemma nth_ud_answers pp (tl : seq tweak) (xs : seq (bytes 16)) (t0 : tweak)
    (x0 k0 : bytes 16) j :
  size xs = size tl -> j < size tl ->
  nth k0 (ud_answers true pp [seq Some t | t <- tl] xs) j =
  Th pp (nth t0 tl j) (nth x0 xs j).
Proof.
elim: tl xs j => [|t tl ih] [|x xs] j //= [hs] hj.
case: j hj => [|j] hj //=.
exact: ih.
Qed.

Lemma size_ud_answers b pp (ts : seq (option tweak)) (xs : seq (bytes 16)) :
  size xs = size ts -> size (ud_answers b pp ts xs) = size ts.
Proof.
elim: ts xs => [|t ts ih] [|x xs] //= [hs].
by rewrite ih.
Qed.

Lemma ud_fkeys_target pp (xs : seq (bytes 16)) keys0 j m :
  size xs = ud_fcap -> j < ud_fcap ->
  getm (ud_fkeys true pp xs keys0) (ud_fa j) = Some (Th pp (ud_ft j) m) ->
  exists x : bytes 16,
    getm (qmap_from 0 (zip ud_ftweaks [seq tval x | x <- xs])) j =
      Some (ud_ft j, tval x) /\
    Th pp (ud_ft j) m = Th pp (ud_ft j) x.
Proof.
move=> hsz hj hg.
case: xs hsz hg => [|x0 xs] hsz hg.
- exfalso.
  move: hsz hj.
  rewrite /= => <-.
  by rewrite ltn0.
- have hsz' : size (x0 :: xs) = size ud_ftweaks := etrans hsz (esym size_ud_ftweaks).
  have hja : j < size (slh_ud_schedule ud_fpos) :=
    eq_ind_r (fun n => j < n) hj size_ud_schedule_fpos.
  have hjt : j < size ud_ftweaks :=
    eq_ind_r (fun n => j < n) hj size_ud_ftweaks.
  have hjx : j < size (x0 :: xs) := eq_ind_r (fun n => j < n) hj hsz.
  have hq : size (ud_answers true pp ud_fqueries (x0 :: xs)) =
      size (slh_ud_schedule ud_fpos) :=
    etrans (size_ud_answers true pp ud_fqueries (x0 :: xs)
      (etrans hsz (esym size_fqueries)))
      (etrans size_fqueries (esym size_ud_schedule_fpos)).
  have hn := getm_stack_nth (slh_ud_schedule ud_fpos)
    (ud_answers true pp ud_fqueries (x0 :: xs)) keys0
    (ud_address (0, 0, 0) 0 0) x0 j (ud_schedule_uniq ud_fpos) hq hja.
  have e : Some (nth x0 (ud_answers true pp ud_fqueries (x0 :: xs)) j) =
      Some (Th pp (ud_ft j) m) := etrans (esym hn) hg.
  have hn2 := nth_ud_answers pp ud_ftweaks (x0 :: xs)
    (slh_wots_pk_tweak (0, 0, 0)) x0 x0 j hsz' hjt.
  have e2 : Some (Th pp (ud_ft j) (nth x0 (x0 :: xs) j)) =
      Some (Th pp (ud_ft j) m) := etrans (f_equal Some (esym hn2)) e.
  exists (nth x0 (x0 :: xs) j).
  split.
  + have hq' := qmap_from_get 0
      (zip ud_ftweaks [seq tval x | x <- (x0 :: xs)]) j.
    rewrite add0n in hq'.
    rewrite hq' (qnth_zip _ _ (slh_wots_pk_tweak (0, 0, 0)) (tval x0)).
    * by rewrite size_map; exact: esym hsz'.
    * exact: hjt.
    * by rewrite /ud_ft (nth_map x0 (tval x0)) //.
  + by case: e2 => <-.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Operations *)

Lemma slh_pk_game_gen hedged q_s b K :
  resolve (slh_pk_game hedged q_s b K)
    (slh_GEN, ('unit, slh_public_key)) tt = slh_p_gen_body b.
Proof. by rewrite /resolve /slh_pk_game /= coerce_kleisliE. Qed.

Lemma slh_pk_game_sign hedged q_s b K cm :
  resolve (slh_pk_game hedged q_s b K)
    (slh_SIGN, (slh_message, 'option slh_signature)) cm =
  slh_ud_sign_body ud_fpos hedged q_s cm.
Proof. by rewrite /resolve /slh_pk_game /= coerce_kleisliE. Qed.

Lemma slh_pk_game_check hedged q_s b K c :
  resolve (slh_pk_game hedged q_s b K)
    (slh_CHECK, (slh_message × slh_signature, 'bool)) c = slh_filtered_check K c.
Proof. by rewrite /resolve /slh_pk_game /= coerce_kleisliE. Qed.

Lemma R_slh_pre_gen cand hedged q_s K :
  resolve (R_slh_pre cand hedged q_s K)
    (slh_GEN, ('unit, slh_public_key)) tt = slh_final_red_gen.
Proof. by rewrite /resolve /R_slh_pre /= coerce_kleisliE. Qed.

Lemma R_slh_pre_sign cand hedged q_s K cm :
  resolve (R_slh_pre cand hedged q_s K)
    (slh_SIGN, (slh_message, 'option slh_signature)) cm =
  slh_ud_sign_body ud_fpos hedged q_s cm.
Proof. by rewrite /resolve /R_slh_pre /= coerce_kleisliE. Qed.

Lemma R_slh_pre_check cand hedged q_s K c :
  resolve (R_slh_pre cand hedged q_s K)
    (slh_CHECK, (slh_message × slh_signature, 'bool)) c = slh_pre_check cand K c.
Proof. by rewrite /resolve /R_slh_pre /= coerce_kleisliE. Qed.

Lemma pre_inv_loc_get l : l.1 \notin domm pre_service_locs -> get_pre_cond l pre_inv.
Proof. exact: pre_inv_get. Qed.

Lemma pre_sign_stable hedged q_s cm :
  code_stable pre_inv (slh_ud_sign_body ud_fpos hedged q_s cm).
Proof.
rewrite /slh_ud_sign_body /slh_ud_sign_rest.
simpl.
split.
- apply: pre_inv_get; rewrite /pre_service_locs /batch_pre_locs; fmap_solve.
- move=> sto.
  case: sto => [st|]; last by [].
  simpl.
  split; first (apply: pre_inv_get; rewrite /pre_service_locs /batch_pre_locs; fmap_solve).
  move=> done.
  case: done; first by [].
  simpl.
  split; first (apply: pre_inv_get; rewrite /pre_service_locs /batch_pre_locs; fmap_solve).
  move=> count.
  case: (count < q_s); last by [].
  simpl.
  split; first (apply: pre_inv_put; done).
  split; first (apply: pre_inv_get; rewrite /pre_service_locs /batch_pre_locs; fmap_solve).
  move=> log.
  split; first (apply: pre_inv_put; done).
  case: (slh_message_valid cm); last by [].
  apply: code_stable_bind.
  + case: hedged.
    * apply: (code_stable_valid emptym).
      -- by move=> l /fhas_empty.
      -- by move=> l v /fhas_empty.
    * by [].
  + move=> random.
    split; first (apply: pre_inv_get; rewrite /pre_service_locs /batch_pre_locs; fmap_solve).
    move=> table.
    case: (table _) => [R|]; first by [].
    apply: code_stable_bind.
    * simpl.
      do 16 move=> ?.
      split; first (apply: pre_inv_put; done).
      by [].
    * by [].
Qed.

Lemma pre_filtered_check_stable K candidate :
  code_stable pre_inv (slh_filtered_check K candidate).
Proof.
rewrite /slh_filtered_check.
simpl.
split; first (apply: pre_inv_get; rewrite /pre_service_locs /batch_pre_locs; fmap_solve).
move=> sto.
case: sto => [st|]; last by [].
simpl.
split; first (apply: pre_inv_get; rewrite /pre_service_locs /batch_pre_locs; fmap_solve).
move=> done.
case: done; first by [].
simpl.
split; first (apply: pre_inv_get; rewrite /pre_service_locs /batch_pre_locs; fmap_solve).
move=> log.
split; first (apply: pre_inv_put; done).
by [].
Qed.

Lemma pre_sign_sim cand hedged q_s K cm (G : raw_package) :
  ⊢ ⦃ λ '(s0, s1), pre_inv (s0, s1) ⦄
    resolve (slh_pk_game hedged q_s true (slh_pre_hybrid cand K true))
      (slh_SIGN, (slh_message, 'option slh_signature)) cm
    ≈ code_link (resolve (R_slh_pre cand hedged q_s K)
        (slh_SIGN, (slh_message, 'option slh_signature)) cm) G
  ⦃ λ '(x, s0) '(y, s1), x = y /\ pre_inv (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_sign hedged q_s true _ cm)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c => code_link c G)
  (R_slh_pre_sign cand hedged q_s K cm))).
have hv : ValidCode slh_locations [interface]
    (slh_ud_sign_body ud_fpos hedged q_s cm).
{ rewrite /slh_ud_sign_body /slh_ud_sign_rest /slh_randomizer.
  ssprove_valid. }
rewrite (code_link_scheme _ _ _ _ hv).
apply: r_code_stable.
exact: pre_sign_stable.
Qed.

Arguments pre_inv : simpl never.

Lemma pre_invE h0 h1 :
  pre_inv (h0, h1) ->
  heap_ignore pre_service_locs (h0, h1) /\
  pre_rel (get_heap h1 slh_state_loc) (get_heap h1 batch_done_loc)
    (get_heap h1 (pre_pp_loc shrincs_thf)) (get_heap h1 (pre_tgts_loc shrincs_thf))
    (get_heap h1 (pre_tws_loc shrincs_thf)) (get_heap h1 pre_rev_loc).
Proof. by move=> [h2 h3]; split. Qed.

Arguments pre_rel : simpl never.

Lemma pre_check_known (cand : slh_pre_cand) (K : slh_filter) (b : bool)
    candidate h :
  pre_rel (get_heap h slh_state_loc) (get_heap h batch_done_loc)
    (get_heap h (pre_pp_loc shrincs_thf)) (get_heap h (pre_tgts_loc shrincs_thf))
    (get_heap h (pre_tws_loc shrincs_thf)) (get_heap h pre_rev_loc) ->
  Pr_code (code_link (slh_pre_check cand K candidate)
    (val (G_batch_pre shrincs_thf slh_wots_chain_class ud_fcap ud_pin ud_fqueries b))) h =
  Pr_code (slh_filtered_check (slh_pre_hybrid cand K b) candidate) h.
Proof.
move=> hrel.
rewrite /slh_pre_check /slh_filtered_check.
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
  rewrite /slh_accept /slh_pre_hybrid in hacc |- *.
  rewrite andbA hacc /=.
  reflexivity.
- move: (hacc).
  rewrite /slh_accept => /andP [hacc0 hK].
  have hrel' := hrel.
  rewrite hs /pre_rel /= in hrel'.
  case: hrel' => hp htw hrv [xs [keys0 [hsz htg hkeys]]].
  case hw: (slh_pre_wit cand st.1 st.2 candidate.1 candidate.2) => [[j m]|].
  + have [x [hgt hth]] : exists x : bytes 16,
        getm (get_heap h (pre_tgts_loc shrincs_thf)) j =
          Some (ud_ft j, tval x) /\
        Th st.2.1 (ud_ft j) m = Th st.2.1 (ud_ft j) x.
    { move: hw; rewrite /slh_pre_wit.
      case hc: (cand st.1 st.2 candidate.1 candidate.2) => [[j0 m0]|] //.
      case hcond: ((j0 < ud_fcap) && (getm st.1 (ud_fa j0) ==
        Some (Th st.2.1 (ud_ft j0) m0))) => // [= <- <-].
      move/andP: hcond => [hj /eqP hg].
      have hg' : getm (ud_fkeys true st.2.1 xs keys0) (ud_fa j0) =
          Some (Th st.2.1 (ud_ft j0) m0) by rewrite -hkeys.
      have [x [hq he]] := ud_fkeys_target _ _ _ _ _ hsz hj hg'.
      by exists x; rewrite htg; split. }
    cbn [code_link].
    rewrite (pre_batch_check_known ud_pin ud_fqueries ud_fcap slh_wots_chain_class b _
      st.2.1 j (ud_ft j) (tval x) m (fun b0 => ret b0) h1).
    * by rewrite /h1 get_set_heap_neq.
    * by rewrite /h1 get_set_heap_neq.
    * by rewrite /h1 get_set_heap_neq.
    * rewrite hth eqxx andbT.
      rewrite /slh_pre_hybrid.
      by rewrite hacc0 hK hw /= ?andbT ?orbF.
  + cbn [code_link].
    rewrite /slh_pre_hybrid.
    rewrite hacc0 hK hw /=.
    by rewrite orbT.
Qed.

Lemma pre_check_sim cand hedged q_s K b candidate :
  ⊢ ⦃ λ '(s0, s1), pre_inv (s0, s1) ⦄
    resolve (slh_pk_game hedged q_s true (slh_pre_hybrid cand K b))
      (slh_CHECK, (slh_message × slh_signature, 'bool)) candidate
    ≈ code_link (resolve (R_slh_pre cand hedged q_s K)
        (slh_CHECK, (slh_message × slh_signature, 'bool)) candidate)
      (val (G_batch_pre shrincs_thf slh_wots_chain_class ud_fcap ud_pin ud_fqueries b))
  ⦃ λ '(x, s0) '(y, s1), x = y /\ pre_inv (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_check hedged q_s true _ candidate)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c' => code_link c'
  (val (G_batch_pre shrincs_thf slh_wots_chain_class ud_fcap ud_pin ud_fqueries b)))
  (R_slh_pre_check cand hedged q_s K candidate))).
eapply r_pr_code_rhs.
- move=> h0 h1 hi.
  apply: pre_check_known.
  by have [_ hr] := pre_invE h0 h1 hi.
- apply: r_code_stable.
  exact: pre_filtered_check_stable.
Qed.

(* ------------------------------------------------------------------ *)
(** ** GEN *)

Lemma pre_batch_gen_link b :
  code_link (call [ batch_gen ] : { 'unit ~> batch_output shrincs_thf } tt)
    (val (G_batch_pre shrincs_thf slh_wots_chain_class ud_fcap ud_pin ud_fqueries b)) =
  (done ← get batch_done_loc ;;
   #assert ~~ done ;;
   #assert ~~ slh_wots_chain_class ud_pin.1 ;;
   ppo ← get (pre_pp_loc shrincs_thf) ;;
   pp ← match ppo with
        | Some pp => ret pp
        | None => pp ← th_dPP shrincs_thf ;;
                  #put (pre_pp_loc shrincs_thf) := Some pp ;; ret pp
        end ;;
   ys ← batch_loop shrincs_thf
     (batch_pre_local shrincs_thf slh_wots_chain_class ud_fcap pp) ud_fqueries ;;
   #put pre_rev_loc := true ;;
   #put batch_done_loc := true ;;
   ret (pp, ys)).
Proof.
cbn [code_link].
rewrite bind_ret.
rewrite /resolve /G_batch_pre /= coerce_kleisliE.
reflexivity.
Qed.

Lemma pre_inv_store h0 h1 (st : shrincs_slh_secret_table * slh_public_key)
    (xs : seq (bytes 16)) keys0 :
  heap_ignore pre_service_locs (h0, h1) ->
  get_heap h1 (pre_pp_loc shrincs_thf) = Some st.2.1 ->
  get_heap h1 (pre_tws_loc shrincs_thf) = ud_ftweaks ->
  get_heap h1 pre_rev_loc = true ->
  get_heap h1 (pre_tgts_loc shrincs_thf) =
    qmap_from 0 (zip ud_ftweaks [seq tval x | x <- xs]) ->
  size xs = ud_fcap ->
  st.1 = ud_fkeys true st.2.1 xs keys0 ->
  pre_inv (set_heap h0 slh_state_loc (Some st), set_heap h1 slh_state_loc (Some st)).
Proof.
move=> hi hp htw hrv htg hsz hk.
split.
- apply: put_pre_cond_heap_ignore.
  exact: hi.
- change (pre_rel
    (get_heap (set_heap h1 slh_state_loc (Some st)) slh_state_loc)
    (get_heap (set_heap h1 slh_state_loc (Some st)) batch_done_loc)
    (get_heap (set_heap h1 slh_state_loc (Some st)) (pre_pp_loc shrincs_thf))
    (get_heap (set_heap h1 slh_state_loc (Some st)) (pre_tgts_loc shrincs_thf))
    (get_heap (set_heap h1 slh_state_loc (Some st)) (pre_tws_loc shrincs_thf))
    (get_heap (set_heap h1 slh_state_loc (Some st)) pre_rev_loc)).
  rewrite get_set_heap_eq !get_set_heap_neq //.
  rewrite /pre_rel.
  split=> //.
  by exists xs, keys0.
Qed.

Lemma ud_fqueries_unfold : ud_fqueries = [seq Some t | t <- ud_ftweaks].
Proof. reflexivity. Qed.

Lemma pre_service_tws : (pre_tws_loc shrincs_thf).1 \in domm pre_service_locs.
Proof.
by rewrite /pre_service_locs /batch_pre_locs; apply: fhas_in; fmap_solve.
Qed.

Lemma pre_service_tgts : (pre_tgts_loc shrincs_thf).1 \in domm pre_service_locs.
Proof.
by rewrite /pre_service_locs /batch_pre_locs; apply: fhas_in; fmap_solve.
Qed.

Lemma pre_service_rev : pre_rev_loc.1 \in domm pre_service_locs.
Proof.
by rewrite /pre_service_locs /batch_pre_locs; apply: fhas_in; fmap_solve.
Qed.

Lemma pre_service_done : batch_done_loc.1 \in domm pre_service_locs.
Proof.
by rewrite /pre_service_locs /batch_pre_locs; apply: fhas_in; fmap_solve.
Qed.

Lemma pre_service_pp : (pre_pp_loc shrincs_thf).1 \in domm pre_service_locs.
Proof.
by rewrite /pre_service_locs /batch_pre_locs; apply: fhas_in; fmap_solve.
Qed.

Local Opaque ud_root ud_lookup.

Definition pre_after (pp : bytes 16) (xs : seq (bytes 16)) : precond :=
  fun '(a0, a1) =>
    [/\ heap_ignore pre_service_locs (a0, a1),
        get_heap a1 pre_rev_loc = true,
        get_heap a1 (pre_tws_loc shrincs_thf) = ud_ftweaks,
        get_heap a1 (pre_tgts_loc shrincs_thf) =
          qmap_from 0 (zip ud_ftweaks [seq tval x | x <- xs])
      & get_heap a1 (pre_pp_loc shrincs_thf) = Some pp].

Lemma bind_putr {A B : choiceType} (l : Location) (v : l)
    (c : raw_code A) (k : A -> raw_code B) :
  bind (putr l v c) k = putr l v (bind c k).
Proof. reflexivity. Qed.

Lemma pre_gen_sim b :
  ⊢ ⦃ pre_inv ⦄
    slh_p_gen_body true
  ≈ code_link slh_final_red_gen
      (val (G_batch_pre shrincs_thf slh_wots_chain_class ud_fcap ud_pin ud_fqueries b))
  ⦃ λ '(x, h0) '(y, h1), x = y /\ pre_inv (h0, h1) ⦄.
Proof.
unfold slh_p_gen_body, slh_final_red_gen.
rewrite code_link_getr'.
have hsync : ProvenBy (syncs slh_state_loc) pre_inv.
{ move=> [h0 h1] hi.
  apply: (pre_inv_get slh_state_loc _ h0 h1 hi).
  by rewrite /pre_service_locs /batch_pre_locs; fmap_solve. }
eapply rpre_weaken_rule with (pre := fun '(s0, s1) => pre_inv (s0, s1));
  last by move=> h0 h1 hpre.
eapply (@r_get_vs_get_remember_rhs _ _ _ _ _ _ _ hsync).
move=> sto.
case: sto => [st|].
- apply: r_fail.
- rewrite code_link_assertD.
  apply: r_assertD_same => e.
  rewrite code_link_getr'.
  have hd_sync : ProvenBy (syncs slh_done_loc)
      (pre_inv ⋊ rem_rhs slh_state_loc None).
  { move=> [h0 h1] [hi _].
    apply: (pre_inv_get slh_done_loc _ h0 h1 hi).
    by rewrite /pre_service_locs /batch_pre_locs; fmap_solve. }
  eapply (@r_get_vs_get_remember_rhs _ _ _ _ _ _ _ hd_sync).
  move=> done.
  case: done.
  + apply: r_fail.
  + rewrite code_link_assertD.
    apply: r_assertD_same => e'.
    rewrite code_link_bind pre_batch_gen_link.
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
         eapply (r_get_bind_rhs (pre_pp_loc shrincs_thf) None).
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
            eapply r_put_bind_rhs with (pre' := pre_loop_pre pre_service_locs
              (Some pp) [::] [::]).
            ** move=> h0 h1 [[[hi hs] hd] _].
               move: hs hd.
               rewrite /rel_app /rem_rhs /=.
               move=> hs hd.
               rewrite hd in hs.
               case: hs => _ _ htg htw hrv.
               split.
               --- apply: heap_ignore_set_r hi.
                   exact: pre_service_pp.
               --- by rewrite get_set_heap_neq.
               --- by rewrite get_set_heap_neq.
               --- by rewrite get_set_heap_neq //; exact: htg.
               --- split; first by [].
                   by rewrite get_set_heap_eq.
            ** apply: rhl_ret_r.
               eapply rhl_assoc_r.
               have hu : uniq ([::] ++ ud_ftweaks) := ud_ftweaks_uniq.
               have hbud : size ([::] : seq tweak) + size ud_ftweaks <= ud_fcap :=
                 eq_leq (etrans (add0n _) size_ud_ftweaks).
               have hloop := pre_loop_sampling slh_wots_chain_class pre_service_locs
                 pre_service_tws pre_service_tgts ud_fcap pp (Some pp)
                 ud_ftweaks [::] [::] ud_ftweaks_class hu hbud.
               rewrite -ud_fqueries_unfold size_ud_ftweaks in hloop.
               eapply r_bind.
               --- eapply rpre_weaken_rule; first exact: hloop.
                   by move=> h0 h1 hpre.
               --- move=> xs ys.
                   apply: rpre_hypothesis_rule => h0 h1 [hp [hsz hy]].
                   have hys : ys = ud_fans true pp xs := hy.
                   case: hp => hi hr htw htg [hcs hpp].
                   rewrite cat0s in htw.
                   rewrite cat0s in htg.
                   clear hloop hu hbud hcs hsync hd_sync e e'.
                   eapply rpre_weaken_rule with (pre := fun '(a0, a1) =>
                     [/\ heap_ignore pre_service_locs (a0, a1),
                         get_heap a1 pre_rev_loc = false,
                         get_heap a1 (pre_tws_loc shrincs_thf) = ud_ftweaks,
                         get_heap a1 (pre_tgts_loc shrincs_thf) =
                           qmap_from 0 (zip ud_ftweaks [seq tval x | x <- xs])
                       & get_heap a1 (pre_pp_loc shrincs_thf) = Some pp]);
                     last first.
                   { move=> a0 a1 [e0 e1].
                     rewrite /= in e0 e1.
                     rewrite e0 e1.
                     split; [exact: hi | exact: hr | exact: htw | exact: htg | exact: hpp]. }
                   eapply r_pr_code_rhs_state with
                     (f := fun h => set_heap (set_heap h pre_rev_loc true)
                                      batch_done_loc true)
                     (c1' := code_link
                       (keys0 ← slh_sample_keys slh_secret_schedule ;;
                        ud_fk pp (keys_stack (slh_ud_schedule ud_fpos) ys keys0))
                       (val (G_batch_pre shrincs_thf slh_wots_chain_class ud_fcap ud_pin
                         ud_fqueries b)))
                     (pre' := pre_after pp xs).
                   { move=> a0 a1 _.
                     rewrite !bind_putr !Pr_code_put.
                     reflexivity. }
                   { move=> a0 a1 [hi' hr' htw' htg' hpp'].
                     rewrite /pre_after.
                     split.
                     { apply: heap_ignore_set_r; first exact: pre_service_done.
                       apply: heap_ignore_set_r; first exact: pre_service_rev.
                       exact: hi'. }
                     { by rewrite get_set_heap_neq // get_set_heap_eq. }
                     { by rewrite !get_set_heap_neq. }
                     { by rewrite !get_set_heap_neq. }
                     { by rewrite !get_set_heap_neq. } }
                   rewrite code_link_bind.
                   rewrite (code_link_scheme _ _ _ _
                     (slh_sample_keys_valid emptym [interface]
                       slh_secret_schedule)).
                   eapply (@r_scheme_bind shrincs_slh_secret_table
                     slh_public_key (slh_sample_keys slh_secret_schedule));
                     first exact: slh_sample_keys_valid.
                   move=> keys0.
                   rewrite code_link_putr'.
                   rewrite /ud_fk /ud_fkeys /= hy.
                   apply: (r_put_vs_put _ _ _ _ _ _ (pre_after pp xs)).
                   apply: r_ret => h0' h1' hi'.
                   split; first reflexivity.
                   move: hi'; rewrite /set_lhs /set_rhs /=.
                   move=> [s1 [[s0 [hi'' e0]] e1]].
                   rewrite e0 e1.
                   rewrite /pre_after in hi''.
                   case: hi'' => hig hrv' htw' htg' hpp'.
                   apply: (pre_inv_store _ _ _ xs keys0) => //=.
Unshelve.
all: exact: (nat : choiceType).
Qed.

(* ------------------------------------------------------------------ *)
(** ** The perfect equivalence and the advantage *)

Lemma slh_pre_hybrid_true cand K : slh_pre_hybrid cand K true = K.
Proof.
rewrite /slh_pre_hybrid.
apply: boolp.funext => keys.
apply: boolp.funext => pk.
apply: boolp.funext => cm.
apply: boolp.funext => sg.
by rewrite orTb andbT.
Qed.

Unset Default Goal Selector.
Lemma R_slh_pre_perfect cand hedged q_s K b :
  perfect slh_interface
    (slh_pk_game hedged q_s true (slh_pre_hybrid cand K b))
    (R_slh_pre cand hedged q_s K ∘
      G_batch_pre shrincs_thf slh_wots_chain_class ud_fcap ud_pin ud_fqueries b).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ pre_inv).
- cbv beta delta [pre_inv].
  ssprove_invariant.
  cbv beta delta [pre_rel].
  by [].
- move=> id S T x hin.
  rewrite resolve_link.
  rewrite /slh_interface in hin.
  fmap_invert hin.
  + case: x.
    apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_gen hedged q_s true _)).
    apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c => code_link c
      (val (G_batch_pre shrincs_thf slh_wots_chain_class ud_fcap ud_pin ud_fqueries b)))
      (R_slh_pre_gen cand hedged q_s K))).
    eapply rpre_weaken_rule; first exact: (pre_gen_sim b).
    by move=> a b' hpre.
  + exact: (pre_sign_sim cand hedged q_s K x
      (val (G_batch_pre shrincs_thf slh_wots_chain_class ud_fcap ud_pin ud_fqueries b))).
  + exact: (pre_check_sim cand hedged q_s K b x).
Qed.
Set Default Goal Selector "!".

Local Transparent G_batch_pre.

(** The preimage hop in the world [P]. The static batch reduction fixes its
    targets before the digits are known, so it queries every position of
    every chain, with cap [slh_wots_count * 35 * 15]. The hop removes the event
    that the candidate extractor returns a preimage of an override entry.
    For the chain candidate [pcand], an adaptive schedule that computes
    bottom-layer FORS public keys through [EVAL] before reveal, then targets
    only the predecessor position of each positive bottom-layer digit and
    every upper-layer position, would meet the paper's [q2] bound. *)
Lemma slh_pre_hop_advantage cand hedged q_s K (A : adversary slh_interface) :
  Adv (slh_pk_game hedged q_s true K)
    (slh_pk_game hedged q_s true (slh_pre_hybrid cand K false)) A =
  AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class ud_fcap)
    ((A ∘ R_slh_pre cand hedged q_s K)
      ∘ R_batch_pre shrincs_thf ud_pin ud_fqueries).
Proof.
have e : slh_pk_game hedged q_s true K =
    slh_pk_game hedged q_s true (slh_pre_hybrid cand K true) :=
  f_equal (slh_pk_game hedged q_s true) (esym (slh_pre_hybrid_true cand K)).
rewrite e.
rewrite (Adv_perfect_l (R_slh_pre_perfect cand hedged q_s K true)).
rewrite (Adv_perfect_r (R_slh_pre_perfect cand hedged q_s K false)).
rewrite Adv_reduction.
rewrite (Adv_perfect_l (R_batch_pre_real shrincs_thf slh_wots_chain_class ud_fcap
  ud_pin ud_fqueries)).
rewrite (Adv_perfect_r (R_batch_pre_ideal shrincs_thf slh_wots_chain_class ud_fcap
  ud_pin ud_fqueries)).
rewrite Adv_reduction.
reflexivity.
Qed.
