(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_sign_rel

    Signing of the cover game against the simulator over the OpenPRE game.
    The bookkeeping of the two sides is the same code; the invariant
    survives each synchronized write, and the opened slots of a signature
    are the slots of its ITSR entry. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.open_pre.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss bridge.model games bridge.table
  fors.coverage fors.cover fors.sim_keys fors.sim_data fors.sim_sign
  fors.sim_sample fors.sim fors.sim_inv fors.sim_gen fors.sim_open
  sampling.th_form fors.leaf_hop fors.classes.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_wots_sched slh_fors_sched slh_fors_ts slh_secret_schedule
  slh_fors_instance_count expn.

Ltac gsn := repeat (rewrite get_set_heap_neq; first by []).

(* ------------------------------------------------------------------ *)
(** ** Synchronized writes preserve the invariant *)

(** The part of the invariant that relates the endpoint state to the game. *)
Definition sim_rest (h0 h1 : heap) : Prop :=
  match get_heap h0 slh_state_loc with
  | None => sim_none h1 /\ get_heap h0 slh_randomizers_loc = emptym /\
      get_heap h0 slh_itsr_log_loc = [::]
  | Some (keys, pk) =>
      sim_some keys pk h1 (get_heap h0 slh_itsr_log_loc)
        (get_heap h0 slh_randomizers_loc)
  end.

(** The relation to the game reads seven locations of the game's heap and
    the log of signed messages, which may only grow. *)
Definition same_game (h1 h1' : heap) : Prop :=
  get_heap h1' sim_state_loc = get_heap h1 sim_state_loc /\
  get_heap h1' (open_pre.pp_loc sim_T) = get_heap h1 (open_pre.pp_loc sim_T) /\
  get_heap h1' open_pre.initialized_loc = get_heap h1 open_pre.initialized_loc /\
  get_heap h1' open_pre.targets_loc = get_heap h1 open_pre.targets_loc /\
  get_heap h1' open_pre.opened_loc = get_heap h1 open_pre.opened_loc /\
  get_heap h1' open_pre.revealed_loc = get_heap h1 open_pre.revealed_loc /\
  get_heap h1' open_pre.done_loc = get_heap h1 open_pre.done_loc.

Definition log_grows (h1 h1' : heap) : Prop :=
  forall x, x \in get_heap h1 slh_log_loc -> x \in get_heap h1' slh_log_loc.

Lemma rand_inv_log_mono pk (log log' : seq slh_message) ilog table :
  (forall x, x \in log -> x \in log') ->
  rand_inv pk log ilog table -> rand_inv pk log' ilog table.
Proof.
move=> hm [h1 h2].
split; first exact: h1.
move=> e he.
have [cm hcm hh] := h2 e he.
by exists cm; first exact: hm.
Qed.

Lemma sim_some_ext keys pk h1 h1' ilog table :
  same_game h1 h1' -> log_grows h1 h1' ->
  sim_some keys pk h1 ilog table -> sim_some keys pk h1' ilog table.
Proof.
move=> [f1 [f2 [f3 [f4 [f5 [f6 f7]]]]]] hl.
rewrite /sim_some.
rewrite f1 f2 f3 f4 f5 f6 f7.
case: (get_heap h1 sim_state_loc) => [[kW [ys pk']]|] //.
move=> [a [b [c [d [e1 [f [g [h [i [j [k l]]]]]]]]]]].
refine (conj a (conj b (conj c (conj d (conj e1 (conj f (conj g (conj h
  (conj i (conj j (conj k _))))))))))).
exact: rand_inv_log_mono hl l.
Qed.

Lemma sim_none_ext h1 h1' :
  same_game h1 h1' -> sim_none h1 -> sim_none h1'.
Proof.
move=> [f1 [f2 [f3 [f4 [f5 [f6 f7]]]]]].
rewrite /sim_none.
by rewrite f1 f2 f3 f4 f5 f6 f7.
Qed.

Lemma sim_rest_ext h0 h0' h1 h1' :
  get_heap h0' slh_state_loc = get_heap h0 slh_state_loc ->
  get_heap h0' slh_itsr_log_loc = get_heap h0 slh_itsr_log_loc ->
  get_heap h0' slh_randomizers_loc = get_heap h0 slh_randomizers_loc ->
  same_game h1 h1' -> log_grows h1 h1' ->
  sim_rest h0 h1 -> sim_rest h0' h1'.
Proof.
move=> e1 e2 e3 hg hl.
rewrite /sim_rest e1 e2 e3.
case: (get_heap h0 slh_state_loc) => [[keys pk]|].
- exact: sim_some_ext hg hl.
- move=> [hn hr].
  by split; first exact: sim_none_ext hg hn.
Qed.

Lemma sim_inv_put_log h0 h1 (v : slh_log_loc) :
  sim_inv (h0, h1) ->
  (forall x, x \in get_heap h1 slh_log_loc -> x \in v) ->
  sim_inv (set_heap h0 slh_log_loc v, set_heap h1 slh_log_loc v).
Proof.
move=> hpre hv.
move: (hpre) => hpre'.
rewrite /sim_inv in hpre'.
case: hpre' => [hig [hlog [hcnt [hdone [hrand [hilog [hic [hid hmatch]]]]]]]].
have e : fhas sim_private slh_log_loc by rewrite /sim_private; fmap_solve.
rewrite /sim_inv.
split.
- apply: heap_ignore_set_l; first exact: fhas_in e.
  apply: heap_ignore_set_r; first exact: fhas_in e.
  exact: hig.
- (* the synchronized locations *)
  rewrite !(get_set_heap_eq).
  do 7 (split; first by (gsn; try rewrite get_set_heap_eq; first by [] ; try assumption)).
  change (sim_rest (set_heap h0 slh_log_loc v) (set_heap h1 slh_log_loc v)).
  refine (sim_rest_ext h0 _ h1 _ _ _ _ _ _ hmatch).
  1,2,3: by gsn.
  + do 6 (split; first by gsn).
    by gsn.
  + move=> x hx.
    rewrite get_set_heap_eq.
    exact: hv x hx.
Qed.

Lemma sim_inv_put_count h0 h1 (v : slh_count_loc) :
  sim_inv (h0, h1) ->
  sim_inv (set_heap h0 slh_count_loc v, set_heap h1 slh_count_loc v).
Proof.
move=> hpre.
move: (hpre) => hpre'.
rewrite /sim_inv in hpre'.
case: hpre' => [hig [hlog [hcnt [hdone [hrand [hilog [hic [hid hmatch]]]]]]]].
have e : fhas sim_private slh_count_loc by rewrite /sim_private; fmap_solve.
rewrite /sim_inv.
split.
- apply: heap_ignore_set_l; first exact: fhas_in e.
  apply: heap_ignore_set_r; first exact: fhas_in e.
  exact: hig.
- (* the synchronized locations *)
  rewrite !(get_set_heap_eq).
  do 7 (split; first by (gsn; try rewrite get_set_heap_eq; first by [] ; try assumption)).
  change (sim_rest (set_heap h0 slh_count_loc v) (set_heap h1 slh_count_loc v)).
  refine (sim_rest_ext h0 _ h1 _ _ _ _ _ _ hmatch).
  1,2,3: by gsn.
  + do 6 (split; first by gsn).
    by gsn.
  + move=> x hx.
    by rewrite get_set_heap_neq; first by [].
Qed.

Lemma sim_inv_put_itsr_count h0 h1 (v : itsr.itsr_count_loc) :
  sim_inv (h0, h1) ->
  sim_inv (set_heap h0 itsr.itsr_count_loc v, set_heap h1 itsr.itsr_count_loc v).
Proof.
move=> hpre.
move: (hpre) => hpre'.
rewrite /sim_inv in hpre'.
case: hpre' => [hig [hlog [hcnt [hdone [hrand [hilog [hic [hid hmatch]]]]]]]].
have e : fhas sim_private itsr.itsr_count_loc by rewrite /sim_private; fmap_solve.
rewrite /sim_inv.
split.
- apply: heap_ignore_set_l; first exact: fhas_in e.
  apply: heap_ignore_set_r; first exact: fhas_in e.
  exact: hig.
- (* the synchronized locations *)
  rewrite !(get_set_heap_eq).
  do 7 (split; first by (gsn; try rewrite get_set_heap_eq; first by [] ; try assumption)).
  change (sim_rest (set_heap h0 itsr.itsr_count_loc v) (set_heap h1 itsr.itsr_count_loc v)).
  refine (sim_rest_ext h0 _ h1 _ _ _ _ _ _ hmatch).
  1,2,3: by gsn.
  + do 6 (split; first by gsn).
    by gsn.
  + move=> x hx.
    by rewrite get_set_heap_neq; first by [].
Qed.

(* ------------------------------------------------------------------ *)
(** ** Rules for synchronized reads and writes *)

(** Both sides read the same location; the value is handed to the
    continuations together with the facts that both heaps hold it. *)
Lemma r_get_sync {A B : choiceType} (l : Location) (I : precond)
    (k0 : l -> raw_code A) (k1 : l -> raw_code B) (post : postcond A B) :
  (forall s0 s1, I (s0, s1) -> get_heap s0 l = get_heap s1 l) ->
  (forall v,
    ⊢ ⦃ λ '(s0, s1), I (s0, s1) /\ get_heap s0 l = v /\ get_heap s1 l = v ⦄
      k0 v ≈ k1 v ⦃ post ⦄) ->
  ⊢ ⦃ λ '(s0, s1), I (s0, s1) ⦄ x ← get l ;; k0 x ≈ x ← get l ;; k1 x ⦃ post ⦄.
Proof.
move=> hs hk.
have hp : ProvenBy (syncs l) I := fun '(s0, s1) hi => hs s0 s1 hi.
eapply (r_get_vs_get_remember_lhs (ht := hp)) => v.
eapply rpre_weaken_rule; first exact: (hk v).
move=> s0 s1 [h r].
split; first exact: h.
rewrite /rem_lhs /= in r.
split; first exact: r.
by rewrite -(hs s0 s1 h).
Qed.

(** Both sides write the same value. *)
Lemma r_put_sync {A B : choiceType} (l : Location) (v : l) (pre pre' : precond)
    (c0 : raw_code A) (c1 : raw_code B) (post : postcond A B) :
  (forall s0 s1, pre (s0, s1) -> pre' (set_heap s0 l v, set_heap s1 l v)) ->
  ⊢ ⦃ λ '(s0, s1), pre' (s0, s1) ⦄ c0 ≈ c1 ⦃ post ⦄ ->
  ⊢ ⦃ λ '(s0, s1), pre (s0, s1) ⦄ #put l := v ;; c0 ≈ #put l := v ;; c1 ⦃ post ⦄.
Proof.
move=> hI h.
apply: r_put_vs_put.
eapply rpre_weaken_rule; first exact: h.
move=> s0 s1 [s1' [[s0' [hp ->]] ->]].
exact: hI.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The ITSR log grows *)

Lemma slh_ilog_slots_rcons ilog e :
  slh_ilog_slots (rcons ilog e) =
  slh_ilog_slots ilog ++ slh_itsr_slots e.1 e.2.
Proof.
by rewrite /slh_ilog_slots map_rcons flatten_rcons.
Qed.

Lemma sim_some_ilog_rcons keys pk h1 ilog table e :
  (exists2 cm, cm \in get_heap h1 slh_log_loc &
    e.2 = slh_itsr_message pk cm /\ slh_message_valid cm) ->
  sim_some keys pk h1 ilog table ->
  sim_some keys pk h1 (rcons ilog e) table.
Proof.
move=> he.
rewrite /sim_some.
case: (get_heap h1 sim_state_loc) => [[kW [ys pk']]|] //.
move=> [a [b [c [d [e1 [f [g [h [i [j [k [l lc]]]]]]]]]]]].
refine (conj a (conj b (conj c (conj d (conj e1 (conj f (conj g (conj h
  (conj i (conj j (conj _ (conj _ _)))))))))))).
- move=> x hx.
  rewrite slh_ilog_slots_rcons mem_cat.
  by rewrite (k x hx).
- move=> key R hk.
  have [random [cm hh]] := l key R hk.
  exists random, cm.
  case: hh => [h1' h2' h3' h4'].
  split => //.
  by rewrite mem_rcons in_cons h4' orbT.
- move=> e' he'.
  rewrite mem_rcons in_cons in he'.
  case/orP: he' => [/eqP ->|hin]; first exact: he.
  exact: lc e' hin.
Qed.

Lemma sim_inv_put_ilog h0 h1 e :
  sim_inv (h0, h1) ->
  (forall keys pk, get_heap h0 slh_state_loc = Some (keys, pk) ->
    exists2 cm, cm \in get_heap h1 slh_log_loc &
      e.2 = slh_itsr_message pk cm /\ slh_message_valid cm) ->
  get_heap h0 slh_state_loc <> None ->
  sim_inv
    (set_heap h0 slh_itsr_log_loc (rcons (get_heap h0 slh_itsr_log_loc) e),
     set_heap h1 slh_itsr_log_loc (rcons (get_heap h0 slh_itsr_log_loc) e)).
Proof.
move=> hpre hctx hSome.
move: (hpre) => hpre'.
rewrite /sim_inv in hpre'.
case: hpre' => [hig [hlog [hcnt [hdone [hrand [hilog [hic [hid hmatch]]]]]]]].
have eI : fhas sim_private slh_itsr_log_loc by rewrite /sim_private; fmap_solve.
have hg : same_game h1 (set_heap h1 slh_itsr_log_loc
    (rcons (get_heap h0 slh_itsr_log_loc) e)).
{ do 6 (split; first by gsn).
  by gsn. }
rewrite /sim_inv.
split.
- apply: heap_ignore_set_l; first exact: fhas_in eI.
  apply: heap_ignore_set_r; first exact: fhas_in eI.
  exact: hig.
- split; first by gsn.
  split; first by gsn.
  split; first by gsn.
  split; first by gsn.
  split; first by rewrite !get_set_heap_eq.
  split; first by gsn.
  split; first by gsn.
  have hm : sim_rest h0 h1 := hmatch.
  change (sim_rest
    (set_heap h0 slh_itsr_log_loc (rcons (get_heap h0 slh_itsr_log_loc) e))
    (set_heap h1 slh_itsr_log_loc (rcons (get_heap h0 slh_itsr_log_loc) e))).
  set (L := rcons (get_heap h0 slh_itsr_log_loc) e).
  have e1 : get_heap (set_heap h0 slh_itsr_log_loc L) slh_state_loc =
    get_heap h0 slh_state_loc by gsn.
  have e3 : get_heap (set_heap h0 slh_itsr_log_loc L) slh_randomizers_loc =
    get_heap h0 slh_randomizers_loc by gsn.
  have e2 : get_heap (set_heap h0 slh_itsr_log_loc L) slh_itsr_log_loc = L
    by rewrite get_set_heap_eq.
  rewrite /sim_rest e1 e3 e2.
  move: hm.
  rewrite /sim_rest.
  case hs: (get_heap h0 slh_state_loc) => [[keys pk]|] hm.
  - have hgr : log_grows h1 (set_heap h1 slh_itsr_log_loc L).
    { move=> x hx.
      rewrite get_set_heap_neq; first by [].
      exact: hx. }
    apply: sim_some_ext hg hgr _.
    exact: sim_some_ilog_rcons (hctx keys pk hs) hm.
  - by case: hSome.
Qed.

(* ------------------------------------------------------------------ *)
(** ** A randomizer enters the table *)

Lemma sim_some_setm keys pk h1 ilog table key R :
  sim_some keys pk h1 ilog table ->
  (exists random cm,
    [/\ size random = 16, key = (false, random ++ slh_frame cm),
        slh_message_valid cm & (R, slh_itsr_message pk cm) \in ilog]) ->
  sim_some keys pk h1 ilog (setm table key R).
Proof.
rewrite /sim_some.
case: (get_heap h1 sim_state_loc) => [[kW [ys pk']]|] //.
move=> [a [b [c [d [e1 [f [g [h [i [j [k [l lc]]]]]]]]]]]] hnew.
refine (conj a (conj b (conj c (conj d (conj e1 (conj f (conj g (conj h
  (conj i (conj j (conj k (conj _ lc)))))))))))).
move=> key' R' hk.
rewrite setmE in hk.
case hkey: (key' == key).
- move/eqP: hkey => hkey.
  move: hk; rewrite hkey eqxx => [[<-]].
  exact: hnew.
- by rewrite hkey in hk; exact: l key' R' hk.
Qed.

Lemma sim_inv_put_rand h0 h1 keys pk key R :
  sim_inv (h0, h1) ->
  get_heap h0 slh_state_loc = Some (keys, pk) ->
  (exists random cm,
    [/\ size random = 16, key = (false, random ++ slh_frame cm),
        slh_message_valid cm &
        (R, slh_itsr_message pk cm) \in get_heap h0 slh_itsr_log_loc]) ->
  sim_inv
    (set_heap h0 slh_randomizers_loc
       (setm (get_heap h0 slh_randomizers_loc) key R),
     set_heap h1 slh_randomizers_loc
       (setm (get_heap h0 slh_randomizers_loc) key R)).
Proof.
move=> hpre hs hnew.
move: (hpre) => hpre'.
rewrite /sim_inv in hpre'.
case: hpre' => [hig [hlog [hcnt [hdone [hrand [hilog [hic [hid hmatch]]]]]]]].
have eR : fhas sim_private slh_randomizers_loc
  by rewrite /sim_private; fmap_solve.
set (T := setm (get_heap h0 slh_randomizers_loc) key R).
have hg : same_game h1 (set_heap h1 slh_randomizers_loc T).
{ do 6 (split; first by gsn).
  by gsn. }
rewrite /sim_inv.
split.
- apply: heap_ignore_set_l; first exact: fhas_in eR.
  apply: heap_ignore_set_r; first exact: fhas_in eR.
  exact: hig.
- split; first by gsn.
  split; first by gsn.
  split; first by gsn.
  split; first by rewrite !get_set_heap_eq.
  split; first by gsn.
  split; first by gsn.
  split; first by gsn.
  have hm : sim_rest h0 h1 := hmatch.
  change (sim_rest (set_heap h0 slh_randomizers_loc T)
    (set_heap h1 slh_randomizers_loc T)).
  have e1 : get_heap (set_heap h0 slh_randomizers_loc T) slh_state_loc =
    get_heap h0 slh_state_loc by gsn.
  have e3 : get_heap (set_heap h0 slh_randomizers_loc T)
    slh_itsr_log_loc = get_heap h0 slh_itsr_log_loc by gsn.
  have e2 : get_heap (set_heap h0 slh_randomizers_loc T)
    slh_randomizers_loc = T by rewrite get_set_heap_eq.
  rewrite /sim_rest e1 e3 e2 hs.
  move: hm; rewrite /sim_rest hs => hm.
  have hgr : log_grows h1 (set_heap h1 slh_randomizers_loc T).
  { move=> x hx.
    rewrite get_set_heap_neq; first by [].
    exact: hx. }
  apply: sim_some_ext hg hgr _.
  exact: sim_some_setm hm hnew.
Qed.

(* ------------------------------------------------------------------ *)
(** ** A slot of the ITSR log is opened *)

Lemma sim_some_open keys pk h1 ilog table s :
  sim_some keys pk h1 ilog table ->
  s \in slh_ilog_slots ilog ->
  sim_some keys pk
    (set_heap h1 open_pre.opened_loc (rcons (get_heap h1 open_pre.opened_loc) s))
    ilog table.
Proof.
move=> hs hin.
set (h1' := set_heap h1 open_pre.opened_loc
  (rcons (get_heap h1 open_pre.opened_loc) s)).
have f1 : get_heap h1' sim_state_loc = get_heap h1 sim_state_loc by gsn.
have f2 : get_heap h1' (open_pre.pp_loc sim_T) =
  get_heap h1 (open_pre.pp_loc sim_T) by gsn.
have f3 : get_heap h1' open_pre.initialized_loc =
  get_heap h1 open_pre.initialized_loc by gsn.
have f4 : get_heap h1' open_pre.targets_loc =
  get_heap h1 open_pre.targets_loc by gsn.
have f6 : get_heap h1' open_pre.revealed_loc =
  get_heap h1 open_pre.revealed_loc by gsn.
have f7 : get_heap h1' open_pre.done_loc = get_heap h1 open_pre.done_loc
  by gsn.
have f8 : get_heap h1' slh_log_loc = get_heap h1 slh_log_loc by gsn.
have f5 : get_heap h1' open_pre.opened_loc =
  rcons (get_heap h1 open_pre.opened_loc) s by rewrite get_set_heap_eq.
move: hs.
rewrite /sim_some f1 f2 f3 f4 f5 f6 f7 f8.
case: (get_heap h1 sim_state_loc) => [[kW [ys pk']]|] //.
move=> [a [b [c [d [e1 [f [g [h [i [j [k l]]]]]]]]]]].
refine (conj a (conj b (conj c (conj d (conj e1 (conj f (conj g (conj h
  (conj i (conj j (conj _ l))))))))))).
move=> x hx.
rewrite mem_rcons in_cons in hx.
case/orP: hx => [/eqP ->|hx]; first exact: hin.
exact: k x hx.
Qed.

Lemma sim_inv_open h0 h1 s :
  sim_inv (h0, h1) ->
  get_heap h0 slh_state_loc <> None ->
  s \in slh_ilog_slots (get_heap h0 slh_itsr_log_loc) ->
  sim_inv (h0, set_heap h1 open_pre.opened_loc
    (rcons (get_heap h1 open_pre.opened_loc) s)).
Proof.
move=> hpre hSome hin.
move: (hpre) => hpre'.
rewrite /sim_inv in hpre'.
case: hpre' => [hig [hlog [hcnt [hdone [hrand [hilog [hic [hid hmatch]]]]]]]].
have eO : fhas sim_private open_pre.opened_loc
  by rewrite /sim_private; fmap_solve.
rewrite /sim_inv.
split.
- apply: heap_ignore_set_r; first exact: fhas_in eO.
  exact: hig.
- split; first by rewrite hlog; gsn.
  split; first by rewrite hcnt; gsn.
  split; first by rewrite hdone; gsn.
  split; first by rewrite hrand; gsn.
  split; first by rewrite hilog; gsn.
  split; first by rewrite hic; gsn.
  split; first by rewrite hid; gsn.
  move: hmatch.
  case hs: (get_heap h0 slh_state_loc) => [[keys pk]|] hm.
  + exact: sim_some_open hm hin.
  + by case: hSome.
Qed.

Lemma sim_inv_opens slots h0 h1 h1' :
  sim_inv (h0, h1) ->
  get_heap h0 slh_state_loc <> None ->
  {subset slots <= slh_ilog_slots (get_heap h0 slh_itsr_log_loc)} ->
  opens slots h1 h1' ->
  sim_inv (h0, h1').
Proof.
elim: slots h1 => [|s rest ih] h1 hpre hSome hsub hop.
- by rewrite /= in hop; rewrite hop.
- apply: (ih (set_heap h1 open_pre.opened_loc
      (rcons (get_heap h1 open_pre.opened_loc) s)) _ hSome _ hop).
  + apply: sim_inv_open hpre hSome _.
    apply: hsub.
    by rewrite in_cons eqxx.
  + move=> x hx.
    apply: hsub.
    by rewrite in_cons hx orbT.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Signing *)

Lemma slh_cover_sign_resolve acc hedged q_s f cm :
  resolve (slh_cover_game acc hedged q_s f)
    (mkopsig slh_SIGN slh_message ('option slh_signature)) cm =
  slh_sign_with (slh_cover_fresh q_s) hedged q_s cm.
Proof. by rewrite /slh_cover_game /resolve /= coerce_kleisliE. Qed.

Lemma slh_sim_sign_resolve hedged q_s cm :
  resolve (slh_sim hedged q_s)
    (mkopsig slh_SIGN slh_message ('option slh_signature)) cm =
  sim_sign_body hedged q_s cm.
Proof. by rewrite /slh_sim /resolve /= coerce_kleisliE. Qed.

Lemma sim_state_none h0 h1 :
  sim_inv (h0, h1) -> get_heap h0 slh_state_loc = None ->
  get_heap h1 sim_state_loc = None.
Proof.
move=> hpre hs.
move: hpre; rewrite /sim_inv.
move=> [_ [_ [_ [_ [_ [_ [_ [_ hm]]]]]]]].
move: hm; rewrite hs => [[hn _]].
exact: hn.1.
Qed.

(** What a generated state says about the heap of the game. *)
Lemma sim_state_some h0 h1 keys pk :
  sim_inv (h0, h1) -> get_heap h0 slh_state_loc = Some (keys, pk) ->
  exists kW ys,
    [/\ get_heap h1 sim_state_loc = Some (kW, (ys, pk)),
        keys = slh_keys kW (get_heap h1 open_pre.targets_loc),
        size kW = size slh_wots_sched,
        size (get_heap h1 open_pre.targets_loc) = size slh_fors_sched &
        ys = [seq th_eval sim_T pk.1 tx.1 (shrincs_fors_dspr_encode tx.2)
              | tx <- zip slh_fors_ts (get_heap h1 open_pre.targets_loc)]].
Proof.
move=> hpre hs.
move: hpre; rewrite /sim_inv.
move=> [_ [_ [_ [_ [_ [_ [_ [_ hm]]]]]]]].
move: hm; rewrite hs /sim_some.
case hS: (get_heap h1 sim_state_loc) => [[kW [ys pk']]|] //.
move=> [a [b [c [d [e1 _]]]]].
exists kW, ys.
have e : pk' = pk := a.
subst pk'.
exact: (And5 erefl b c d e1).
Qed.

Lemma nth_map_iota_gen {T : Type} (f : nat -> T) n j :
  j < n -> nth (f 0) [seq f k | k <- iota 0 n] j = f j.
Proof.
move=> hj.
by rewrite (nth_map 0) ?size_iota // nth_iota.
Qed.

Lemma nth_slh_fors_ts j :
  j < size slh_fors_ts ->
  nth (slh_fors_slot_tweak 0) slh_fors_ts j = slh_fors_slot_tweak j.
Proof.
move=> hj.
have hj' : j < slh_fors_instance_count * slh_fors_span
  by rewrite -size_slh_fors_ts.
Local Transparent slh_fors_ts.
exact: (nth_map_iota_gen slh_fors_slot_tweak _ _ hj').
Local Opaque slh_fors_ts.
Qed.

(** The committed leaf images are the hashes of the committed secrets. *)
Lemma slh_ys_nth pp xs ys j :
  ys = [seq th_eval sim_T pp tx.1 (shrincs_fors_dspr_encode tx.2)
         | tx <- zip slh_fors_ts xs] ->
  size xs = size slh_fors_ts -> j < size xs ->
  nth (zeros 16) ys j =
  shrincs_slh_sha256_hash pp
    (shrincs_slh_fors_address (slh_fors_inst (j %/ slh_fors_span)) 0
      (j %% slh_fors_span)) [:: nth (zeros 16) xs j].
Proof.
move=> hys hs hj.
have hz : size (zip slh_fors_ts xs) = size xs by rewrite size_zip hs minnn.
have hjt : j < size slh_fors_ts by rewrite -hs.
rewrite hys (nth_map (slh_fors_slot_tweak 0, zeros 16)) ?hz //.
rewrite nth_zip //.
have ht := nth_slh_fors_ts j hjt.
rewrite /= ht.
symmetry.
exact: (shrincs_slh_sha256_hash_Th pp
  (shrincs_slh_fors_address (slh_fors_inst (j %/ slh_fors_span)) 0
    (j %% slh_fors_span)) [:: nth (zeros 16) xs j] erefl).
Qed.

(** The invariant of signing: the invariant of the simulation, with the
    state of the endpoint and of the simulator named. *)
Definition sign_inv keys pk kW ys xs : precond := fun '(a, b) =>
  sim_inv (a, b) /\
  get_heap a slh_state_loc = Some (keys, pk) /\
  get_heap b sim_state_loc = Some (kW, (ys, pk)) /\
  get_heap b open_pre.targets_loc = xs.

Lemma sign_inv_put_log keys pk kW ys xs h0 h1 (v : slh_log_loc) :
  (forall x, x \in get_heap h1 slh_log_loc -> x \in v) ->
  sign_inv keys pk kW ys xs (h0, h1) ->
  sign_inv keys pk kW ys xs (set_heap h0 slh_log_loc v, set_heap h1 slh_log_loc v).
Proof.
move=> hv [hi [hl [hr ht]]].
split; first exact: sim_inv_put_log hi hv.
split; first by gsn.
split; first by gsn.
by gsn.
Qed.

Lemma sign_inv_put_count keys pk kW ys xs h0 h1 (v : slh_count_loc) :
  sign_inv keys pk kW ys xs (h0, h1) ->
  sign_inv keys pk kW ys xs (set_heap h0 slh_count_loc v, set_heap h1 slh_count_loc v).
Proof.
move=> [hi [hl [hr ht]]].
split; first exact: sim_inv_put_count.
split; first by gsn.
split; first by gsn.
by gsn.
Qed.

Lemma sign_inv_put_itsr_count keys pk kW ys xs h0 h1 (v : itsr.itsr_count_loc) :
  sign_inv keys pk kW ys xs (h0, h1) ->
  sign_inv keys pk kW ys xs (set_heap h0 itsr.itsr_count_loc v, set_heap h1 itsr.itsr_count_loc v).
Proof.
move=> [hi [hl [hr ht]]].
split; first exact: sim_inv_put_itsr_count.
split; first by gsn.
split; first by gsn.
by gsn.
Qed.

Lemma sign_inv_put_ilog keys pk kW ys xs h0 h1 e :
  (exists2 cm, cm \in get_heap h1 slh_log_loc &
    e.2 = slh_itsr_message pk cm /\ slh_message_valid cm) ->
  sign_inv keys pk kW ys xs (h0, h1) ->
  sign_inv keys pk kW ys xs
    (set_heap h0 slh_itsr_log_loc (rcons (get_heap h0 slh_itsr_log_loc) e),
     set_heap h1 slh_itsr_log_loc (rcons (get_heap h0 slh_itsr_log_loc) e)).
Proof.
move=> he [hi [hl [hr ht]]].
split.
- apply: sim_inv_put_ilog hi _ _.
  + move=> k' p' hs'.
    rewrite hl in hs'.
    case: hs' => _ <-.
    exact: he.
  + by rewrite hl.
split; first by gsn.
split; first by gsn.
by gsn.
Qed.

Lemma sign_inv_put_rand keys pk kW ys xs h0 h1 key R :
  sign_inv keys pk kW ys xs (h0, h1) ->
  (exists random cm,
    [/\ size random = 16, key = (false, random ++ slh_frame cm),
        slh_message_valid cm &
        (R, slh_itsr_message pk cm) \in get_heap h0 slh_itsr_log_loc]) ->
  sign_inv keys pk kW ys xs
    (set_heap h0 slh_randomizers_loc
       (setm (get_heap h0 slh_randomizers_loc) key R),
     set_heap h1 slh_randomizers_loc
       (setm (get_heap h0 slh_randomizers_loc) key R)).
Proof.
move=> [hi [hl [hr ht]]] hnew.
split; first exact: (sim_inv_put_rand h0 h1 keys pk key R hi hl hnew).
split; first by gsn.
split; first by gsn.
by gsn.
Qed.

(** A generated state: the game is committed, revealed and not finished. *)
Lemma sim_state_ready h0 h1 keys pk :
  sim_inv (h0, h1) -> get_heap h0 slh_state_loc = Some (keys, pk) ->
  get_heap h1 open_pre.done_loc = false /\
  get_heap h1 open_pre.initialized_loc = true /\
  get_heap h1 open_pre.revealed_loc = true.
Proof.
move=> hpre hs.
move: hpre; rewrite /sim_inv.
move=> [_ [_ [_ [_ [_ [_ [_ [_ hm]]]]]]]].
move: hm; rewrite hs /sim_some.
case hS: (get_heap h1 sim_state_loc) => [[kW [ys pk']]|] //.
move=> [a [b [c [d [e1 [f [g [h [i _]]]]]]]]].
by split; last split.
Qed.

(** The slots of a signature are committed leaves. *)
Lemma slh_sign_slots_lt R pk cm :
  all (fun j => j < slh_fors_instance_count * slh_fors_span)
    (slh_sign_slots R pk cm).
Proof.
apply/allP => j.
rewrite /slh_sign_slots => /mapP [jj _ ->].
have [hI _] := slh_sign_coord_inst R pk cm.
have hi := slh_fors_index_lt (slh_sign_indices R pk cm) jj.
apply: leq_trans (_ : (slh_sign_inst R pk cm).+1 * slh_fors_span <= _).
- by rewrite mulSn addnC ltn_add2r.
- by rewrite leq_mul2r hI orbT.
Qed.

(** Opening the slots of the signature, then signing from the opened
    secrets, is the endpoint's signature; the opened slots are logged. *)
Lemma r_sign_open keys pk kW ys xs cm R :
  keys = slh_keys kW xs ->
  size kW = size slh_wots_sched ->
  size xs = size slh_fors_sched ->
  ys = [seq th_eval sim_T pk.1 tx.1 (shrincs_fors_dspr_encode tx.2)
         | tx <- zip slh_fors_ts xs] ->
  ⊢ ⦃ λ '(s0, s1), sign_inv keys pk kW ys xs (s0, s1) /\
        {subset slh_sign_slots R pk cm <=
          slh_ilog_slots (get_heap s0 slh_itsr_log_loc)} ⦄
    ret (Some (slh_model_sign keys pk cm R))
  ≈ code_link
      (secrets ← sim_open (slh_sign_slots R pk cm) ;;
       ret (Some (slh_sim_sign (slh_fill slh_wots_sched kW)
         (slh_sim_leaf pk.1 ys) secrets pk cm R)))
      (fors_open_pre true)
  ⦃ λ '(x, h0) '(y, h1), x = y /\ sim_inv (h0, h1) ⦄.
Proof.
move=> hk hkW hxs hys.
rewrite code_link_bind code_link_sim_open.
refine (r_sim_open_rhs xs
  (ret (Some (slh_model_sign keys pk cm R)))
  (fun '(x, h0) '(y, h1) => x = y /\ sim_inv (h0, h1))
  (slh_sign_slots R pk cm)
  (fun '(a, b) => sign_inv keys pk kW ys xs (a, b) /\
     {subset slh_sign_slots R pk cm <=
       slh_ilog_slots (get_heap a slh_itsr_log_loc)})
  (fun r => code_link (ret (Some (slh_sim_sign (slh_fill slh_wots_sched kW)
     (slh_sim_leaf pk.1 ys) r pk cm R))) (fors_open_pre true))
  ?[hready] ?[hmain]).
[hready]: {
  move=> a b [[hi [hl [hr ht]]] _].
  have [hd [hin hrv]] := sim_state_ready a b keys pk hi hl.
  have hsz : size xs = size slh_fors_ts := etrans hxs (esym slh_fors_ts_size_sched).
  split; first exact: hd.
  split; first exact: hin.
  split; first exact: hrv.
  split; first exact: ht.
  split; first exact: hsz.
  have hs2 : size xs = (slh_fors_instance_count * slh_fors_span)%nat
    := etrans hsz size_slh_fors_ts.
  rewrite hs2.
  exact: slh_sign_slots_lt. }
[hmain]: {
  eapply r_ret => s0 s1 [b' [[[hi [hl [hr ht]]] hsub] hop]].
  split.
  - (* the signatures agree *)
    have hsz : size xs = size slh_fors_ts :=
      etrans hxs (esym slh_fors_ts_size_sched).
    have hys' : forall j, j < (slh_fors_instance_count * slh_fors_span)%nat ->
      nth (zeros 16) ys j =
      shrincs_slh_sha256_hash pk.1
        (shrincs_slh_fors_address (slh_fors_inst (j %/ slh_fors_span)) 0
          (j %% slh_fors_span)) [:: nth (zeros 16) xs j].
    { move=> j hj.
      apply: slh_ys_nth hys hsz _.
      have hx2 : size xs = (slh_fors_instance_count * slh_fors_span)%nat :=
        etrans hxs size_slh_fors_sched.
      rewrite hx2.
      exact: hj. }
    by rewrite hk (slh_sim_sign_keys kW xs ys pk cm R hkW hxs hys').
  - (* the invariant *)
    apply: sim_inv_opens hi _ hsub hop.
    by rewrite hl. }
Qed.

(* ------------------------------------------------------------------ *)
(** ** The ITSR bookkeeping of a fresh randomizer *)

Lemma slh_cover_fresh_valid q_s pk cm :
  ValidCode
    [fmap itsr.itsr_done_loc; itsr.itsr_count_loc; slh_itsr_log_loc]
    [interface] (slh_cover_fresh q_s pk cm).
Proof.
rewrite /slh_cover_fresh.
ssprove_valid.
Qed.

Lemma slh_cover_fresh_link q_s pk cm G :
  code_link (slh_cover_fresh q_s pk cm) G = slh_cover_fresh q_s pk cm.
Proof. exact: (code_link_scheme _ _ _ _ (slh_cover_fresh_valid q_s pk cm)). Qed.

(** The invariant of signing, together with the value of the table of
    randomizers. *)
Definition sign_tab keys pk kW ys xs tab cm : precond := fun '(a, b) =>
  sign_inv keys pk kW ys xs (a, b) /\ get_heap a slh_randomizers_loc = tab /\
  cm \in get_heap b slh_log_loc.

Lemma sign_tab_put_itsr_count keys pk kW ys xs tab cm h0 h1 (v : itsr.itsr_count_loc) :
  sign_tab keys pk kW ys xs tab cm (h0, h1) ->
  sign_tab keys pk kW ys xs tab cm
    (set_heap h0 itsr.itsr_count_loc v, set_heap h1 itsr.itsr_count_loc v).
Proof.
move=> [hs [ht hc]].
split; first exact: sign_inv_put_itsr_count.
split; first by gsn.
by gsn.
Qed.

Lemma sign_tab_put_ilog keys pk kW ys xs tab cm h0 h1 e :
  (exists2 cm', cm' \in get_heap h1 slh_log_loc &
    e.2 = slh_itsr_message pk cm' /\ slh_message_valid cm') ->
  sign_tab keys pk kW ys xs tab cm (h0, h1) ->
  sign_tab keys pk kW ys xs tab cm
    (set_heap h0 slh_itsr_log_loc (rcons (get_heap h0 slh_itsr_log_loc) e),
     set_heap h1 slh_itsr_log_loc (rcons (get_heap h0 slh_itsr_log_loc) e)).
Proof.
move=> he [hs [ht hc]].
split; first exact: sign_inv_put_ilog he hs.
split; first by gsn.
by gsn.
Qed.

(** Both sides run the same bookkeeping; the result is the fresh randomizer,
    which is in the ITSR log with the message of the signature. *)
Lemma r_cover_fresh keys pk kW ys xs tab q_s cm :
  slh_message_valid cm ->
  ⊢ ⦃ λ '(s0, s1), sign_tab keys pk kW ys xs tab cm (s0, s1) ⦄
    slh_cover_fresh q_s pk cm
  ≈ slh_cover_fresh q_s pk cm
  ⦃ λ '(R, h0) '(R', h1),
      R = R' /\ sign_tab keys pk kW ys xs tab cm (h0, h1) /\
      (R, slh_itsr_message pk cm) \in get_heap h0 slh_itsr_log_loc ⦄.
Proof.
move=> hv.
rewrite /slh_cover_fresh.
eapply (r_get_sync itsr.itsr_done_loc (sign_tab keys pk kW ys xs tab cm)).
{ by move=> a b [[[_ [_ [_ [_ [_ [_ [_ [hd _]]]]]]]] _] _]. }
move=> done.
eapply (rpre_weaken_rule (sign_tab keys pk kW ys xs tab cm));
  last by move=> a b [h _]; exact: h.
eapply r_assertD_same => e.
eapply (r_get_sync itsr.itsr_count_loc (sign_tab keys pk kW ys xs tab cm)).
{ by move=> a b [[[_ [_ [_ [_ [_ [_ [hc _]]]]]]] _] _]. }
move=> count.
eapply (rpre_weaken_rule (sign_tab keys pk kW ys xs tab cm));
  last by move=> a b [h _]; exact: h.
eapply r_assertD_same => e2.
eapply (r_put_sync itsr.itsr_count_loc count.+1 (sign_tab keys pk kW ys xs tab cm)
  (sign_tab keys pk kW ys xs tab cm)).
{ move=> a b hp.
  exact: sign_tab_put_itsr_count. }
eapply r_scheme_bind; first exact: (prog_valid (dBytes 16)).
move=> R.
eapply (r_get_sync slh_itsr_log_loc (sign_tab keys pk kW ys xs tab cm)).
{ by move=> a b [[[_ [_ [_ [_ [_ [hl _]]]]]] _] _]. }
move=> log.
eapply (r_put_sync slh_itsr_log_loc (rcons log (R, slh_itsr_message pk cm))
  (fun '(a, b) => sign_tab keys pk kW ys xs tab cm (a, b) /\
     get_heap a slh_itsr_log_loc = log /\ get_heap b slh_itsr_log_loc = log)
  (fun '(a, b) => sign_tab keys pk kW ys xs tab cm (a, b) /\
     (R, slh_itsr_message pk cm) \in get_heap a slh_itsr_log_loc)).
{ move=> a b [hp [hl _]].
  split.
  - rewrite -hl.
    have hc : cm \in get_heap b slh_log_loc by case: hp => [_ [_ hc]].
    apply: sign_tab_put_ilog _ hp.
    by exists cm.
  - by rewrite get_set_heap_eq mem_rcons in_cons eqxx. }
eapply r_ret => s0 s1 [hp hin].
by split.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The table of randomizers *)

Lemma sim_state_rand h0 h1 keys pk :
  sim_inv (h0, h1) -> get_heap h0 slh_state_loc = Some (keys, pk) ->
  rand_inv pk (get_heap h1 slh_log_loc) (get_heap h0 slh_itsr_log_loc)
    (get_heap h0 slh_randomizers_loc).
Proof.
move=> hpre hs.
move: hpre; rewrite /sim_inv.
move=> [_ [_ [_ [_ [_ [_ [_ [_ hm]]]]]]]].
move: hm; rewrite hs /sim_some.
case hS: (get_heap h1 sim_state_loc) => [[kW [ys pk']]|] //.
by move=> [a [b [c [d [e1 [f [g [h [i [j [k l]]]]]]]]]]].
Qed.

Lemma slh_slots_in_log R pk cm ilog :
  (R, slh_itsr_message pk cm) \in ilog ->
  {subset slh_sign_slots R pk cm <= slh_ilog_slots ilog}.
Proof.
move=> hin x hx.
rewrite slh_sign_slots_itsr in hx.
rewrite /slh_ilog_slots.
apply/flattenP.
exists (slh_itsr_slots R (slh_itsr_message pk cm)) => //.
apply/mapP.
by exists (R, slh_itsr_message pk cm).
Qed.

Lemma rand_hit pk log ilog table (random : bytes 16) cm R :
  rand_inv pk log ilog table -> slh_message_valid cm ->
  getm table (false, random ++ slh_frame cm) = Some R ->
  (R, slh_itsr_message pk cm) \in ilog.
Proof.
move=> hri hv hget.
have [random' [cm' [hs' hk hv' hin]]] := hri.1 _ _ hget.
case: hk => hk.
have hsz : size random = size random' by rewrite size_tuple hs'.
have := @eqseq_cat _ (tval random) random' (slh_frame cm) (slh_frame cm') hsz.
have he : (random ++ slh_frame cm == random' ++ slh_frame cm') = true
  by apply/eqP.
rewrite he => /esym /andP [_ /eqP hf].
have hc : size cm.1 <= 255 by move: hv => /andP [h _].
have hc' : size cm'.1 <= 255 by move: hv' => /andP [h _].
by rewrite (slh_frame_inj cm cm' hc hc' hf).
Qed.

(* ------------------------------------------------------------------ *)
(** ** Signing after the randomizer is chosen *)

Lemma r_sign_tail keys pk kW ys xs q_s cm (random : bytes 16) :
  keys = slh_keys kW xs ->
  size kW = size slh_wots_sched ->
  size xs = size slh_fors_sched ->
  ys = [seq th_eval sim_T pk.1 tx.1 (shrincs_fors_dspr_encode tx.2)
         | tx <- zip slh_fors_ts xs] ->
  slh_message_valid cm ->
  ⊢ ⦃ λ '(s0, s1), sign_inv keys pk kW ys xs (s0, s1) /\
        cm \in get_heap s1 slh_log_loc ⦄
    (table ← get slh_randomizers_loc ;;
     R ← (if getm table (false, random ++ slh_frame cm) is Some R then ret R
       else
         R ← slh_cover_fresh q_s pk cm ;;
         #put slh_randomizers_loc :=
           setm table (false, random ++ slh_frame cm) R ;;
         ret R) ;;
     ret (Some (slh_model_sign keys pk cm R)))
  ≈ code_link
      (table ← get slh_randomizers_loc ;;
       R ← (if getm table (false, random ++ slh_frame cm) is Some R then ret R
         else
           R ← slh_cover_fresh q_s pk cm ;;
           #put slh_randomizers_loc :=
             setm table (false, random ++ slh_frame cm) R ;;
           ret R) ;;
       secrets ← sim_open (slh_sign_slots R pk cm) ;;
       ret (Some (slh_sim_sign (slh_fill slh_wots_sched kW)
         (slh_sim_leaf pk.1 ys) secrets pk cm R)))
      (fors_open_pre true)
  ⦃ λ '(x, h0) '(y, h1), x = y /\ sim_inv (h0, h1) ⦄.
Proof.
move=> hk hkW hxs hys hv.
rewrite code_link_getr.
eapply (r_get_sync slh_randomizers_loc
  (fun '(a, b) => sign_inv keys pk kW ys xs (a, b) /\
     cm \in get_heap b slh_log_loc)).
{ by move=> a b [[[_ [_ [_ [_ [hr _]]]]] _] _]. }
move=> table.
eapply (rpre_weaken_rule (sign_tab keys pk kW ys xs table cm));
  last by move=> a b [[h hc] [e _]]; exact: (conj h (conj e hc)).
rewrite code_link_bind.
case hm: (getm table (false, random ++ slh_frame cm)) => [R|].
- (* a cached randomizer *)
  cbn [bind code_link].
  eapply rpre_weaken_rule; first exact: (r_sign_open keys pk kW ys xs cm R
    hk hkW hxs hys).
  move=> a b [[hs [hl [hr ht]]] [hrt hcm]].
  split; first exact: (conj hs (conj hl (conj hr ht))).
  apply: slh_slots_in_log.
  have hri := sim_state_rand a b keys pk hs hl.
  rewrite -hrt in hm.
  exact: (rand_hit pk _ _ _ random cm R hri hv hm).
- (* a fresh randomizer *)
  rewrite code_link_bind slh_cover_fresh_link.
  rewrite !(bind_assoc (slh_cover_fresh q_s pk cm)).
  refine (r_bind _ _ _ _
    (fun '(a, b) => sign_tab keys pk kW ys xs table cm (a, b)) _ _
    (r_cover_fresh keys pk kW ys xs table q_s cm hv) ?[hf]).
  [hf]: {
  move=> R R'.
  eapply (r_fact (R = R')
    (fun '(a, b) => R = R' /\ sign_tab keys pk kW ys xs table cm (a, b) /\
       (R, slh_itsr_message pk cm) \in get_heap a slh_itsr_log_loc));
    first by move=> s0 s1 [h _].
  move=> hRR.
  subst R'.
  rewrite code_link_putr.
  cbn [bind code_link].
  eapply (r_put_sync slh_randomizers_loc
    (setm table (false, random ++ slh_frame cm) R)
    (fun '(a, b) => R = R /\ sign_tab keys pk kW ys xs table cm (a, b) /\
       (R, slh_itsr_message pk cm) \in get_heap a slh_itsr_log_loc)
    (fun '(a, b) => sign_inv keys pk kW ys xs (a, b) /\
       {subset slh_sign_slots R pk cm <=
         slh_ilog_slots (get_heap a slh_itsr_log_loc)})).
  { move=> a b [_ [[hs [ht hc]] hin]].
    split.
    - rewrite -ht.
      apply: sign_inv_put_rand hs _.
      exists random, cm.
      split => //.
      by rewrite size_tuple.
    - rewrite get_set_heap_neq; first by [].
      exact: slh_slots_in_log hin. }
  exact: (r_sign_open keys pk kW ys xs cm R hk hkW hxs hys). }
Qed.

Section Sign.
Context (acc : slh_acc_fn).

Lemma r_sim_sign hedged q_s f cm :
  ⊢ ⦃ fun '(h0, h1) => sim_inv (h0, h1) ⦄
    resolve (slh_cover_game acc hedged q_s f)
      (mkopsig slh_SIGN slh_message ('option slh_signature)) cm
  ≈ resolve (link (slh_sim hedged q_s) (fors_open_pre true))
      (mkopsig slh_SIGN slh_message ('option slh_signature)) cm
  ⦃ fun '(x, h0) '(y, h1) => x = y /\ sim_inv (h0, h1) ⦄.
Proof.
rewrite slh_cover_sign_resolve resolve_link slh_sim_sign_resolve.
rewrite /slh_sign_with /sim_sign_body.
rewrite code_link_getr.
eapply r_get_remember_lhs => vL.
eapply r_get_remember_rhs => vR.
apply rpre_hypothesis_rule => h0 h1 [[hpre hL] hR].
rewrite /rem_lhs /= in hL.
rewrite /rem_rhs /= in hR.
case: vL hL => [[keys pk]|] hL.
- (* the endpoint is generated *)
  have [kW [ys hf]] := sim_state_some h0 h1 keys pk hpre hL.
  case: hf => [hS hk hkW hxs hys].
  set xs := get_heap h1 open_pre.targets_loc in hk hxs hys.
  rewrite hS in hR.
  subst vR.
  eapply (rpre_weaken_rule (sign_inv keys pk kW ys xs));
    last by move=> a b [/= -> ->].
  rewrite code_link_assertD.
  eapply r_assertD; first by [].
  move=> e0 e1.
  rewrite code_link_getr.
  eapply (r_get_sync slh_done_loc (sign_inv keys pk kW ys xs)).
  { by move=> a b [hi _]; case: hi => [_ [_ [_ [hd _]]]]. }
  move=> done.
  rewrite code_link_assertD.
  eapply r_assertD; first by [].
  move=> e2 e3.
  eapply (rpre_weaken_rule (sign_inv keys pk kW ys xs));
    last by move=> a b [h _]; exact: h.
  rewrite code_link_getr.
  eapply (r_get_sync slh_count_loc (sign_inv keys pk kW ys xs)).
  { by move=> a b [hi _]; case: hi => [_ [_ [hc _]]]. }
  move=> count.
  eapply (rpre_weaken_rule (sign_inv keys pk kW ys xs));
    last by move=> a b [h _]; exact: h.
  rewrite code_link_assertD.
  eapply r_assertD; first by [].
  move=> e4 e5.
  rewrite code_link_putr.
  eapply (r_put_sync slh_count_loc count.+1 (sign_inv keys pk kW ys xs)
    (sign_inv keys pk kW ys xs)).
  { move=> a b hp.
    exact: sign_inv_put_count. }
  rewrite code_link_getr.
  eapply (r_get_sync slh_log_loc (sign_inv keys pk kW ys xs)).
  { by move=> a b [hi _]; case: hi => [_ [hl _]]. }
  move=> log.
  eapply (rpre_weaken_rule (fun '(a, b) =>
    sign_inv keys pk kW ys xs (a, b) /\ get_heap b slh_log_loc = log));
    last by move=> a b [h [_ e]]; exact: (conj h e).
  rewrite code_link_putr.
  eapply (r_put_sync slh_log_loc (cm :: log)
    (fun '(a, b) => sign_inv keys pk kW ys xs (a, b) /\
       get_heap b slh_log_loc = log)
    (fun '(a, b) => sign_inv keys pk kW ys xs (a, b) /\
       cm \in get_heap b slh_log_loc)).
  { move=> a b [hp hl].
    split.
    - apply: sign_inv_put_log _ hp.
      move=> x hx.
      rewrite hl in hx.
      by rewrite in_cons hx orbT.
    - by rewrite get_set_heap_eq in_cons eqxx. }
  rewrite code_link_if.
  case hv: (slh_message_valid cm).
  + (* a valid message *)
    rewrite code_link_bind.
    case: hedged.
    * (* hedged: a fresh sample *)
      rewrite (code_link_scheme emptym _ _ _ (prog_valid (dBytes 16))).
      eapply r_scheme_bind; first exact: (prog_valid (dBytes 16)).
      move=> random.
      exact: (r_sign_tail keys pk kW ys xs q_s cm random hk hkW hxs hys hv).
    * (* deterministic: the public seed *)
      cbn [bind code_link].
      exact: (r_sign_tail keys pk kW ys xs q_s cm pk.1 hk hkW hxs hys hv).
  + (* an invalid message *)
    cbn [code_link].
    eapply r_ret => s0 s1 [hi _].
    case: hi => [h _].
    by split.
- (* no state: both sides abort *)
  have hR' := sim_state_none h0 h1 hpre hL.
  rewrite hR' in hR.
  subst vR.
  rewrite code_link_assertD.
  eapply r_assertD; first by [].
  move=> e0 e1.
  by discriminate e0.
Qed.
End Sign.
