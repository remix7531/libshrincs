(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_open

    The opening of a list of leaf slots by the simulator, linked with the
    OpenPRE game, and its relational rule: while every slot is committed, the
    game answers with the stored secrets and records the slots as opened. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.open_pre.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params games bridge.table
  fors.coverage fors.cover fors.sim_keys fors.sim_data fors.sim_sign
  fors.sim fors.sim_gen.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_wots_sched slh_fors_sched slh_fors_ts slh_secret_schedule.

(** The body of the opening oracle of the game. *)
Definition fors_oopen_body (j : nat) : raw_code dspr.node :=
  done ← get open_pre.done_loc ;; #assert ~~ done ;;
  initialized ← get open_pre.initialized_loc ;; #assert initialized ;;
  revealed ← get open_pre.revealed_loc ;; #assert revealed ;;
  xs ← get open_pre.targets_loc ;;
  match open_pre.target_at sim_T slh_fors_ts xs j with
  | None => fail
  | Some (_, x) =>
      opened ← get open_pre.opened_loc ;;
      #put open_pre.opened_loc := rcons opened j ;;
      ret x
  end.

Lemma fors_oopen_resolve j :
  resolve (fors_open_pre true) sim_oopen_sig j = fors_oopen_body j.
Proof. by rewrite /fors_open_pre /resolve /= coerce_kleisliE. Qed.

(** The opening of the slots, as code over the game's heap. *)
Fixpoint sim_open_lnk (slots : seq nat) : raw_code (chList dspr.node) :=
  match slots with
  | [::] => ret [::]
  | s :: rest =>
      x ← fors_oopen_body s ;;
      xs ← sim_open_lnk rest ;;
      ret (x :: xs)
  end.

Lemma code_link_sim_open slots :
  code_link (sim_open slots) (fors_open_pre true) = sim_open_lnk slots.
Proof.
elim: slots => [|s rest ih]; first by [].
cbn [sim_open sim_open_lnk].
cbn [bind code_link].
rewrite fors_oopen_resolve.
apply: bind_ext => x.
rewrite code_link_bind.
rewrite ih.
apply: bind_ext => xs.
reflexivity.
Qed.

(** A committed slot reads its stored secret. *)
Lemma target_at_nth (xs : seq (bytes 16)) j :
  size xs = size slh_fors_ts -> j < size xs ->
  exists t,
    open_pre.target_at sim_T slh_fors_ts xs j = Some (t, nth (zeros 16) xs j).
Proof.
move=> hs hj.
have hz : size (zip slh_fors_ts xs) = size xs by rewrite size_zip hs minnn.
exists (nth (slh_fors_slot_tweak 0) slh_fors_ts j).
rewrite /open_pre.target_at.
rewrite (nth_map (slh_fors_slot_tweak 0, zeros 16)) ?hz //.
by rewrite nth_zip // -hs.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The relational rule of the opening *)

(** The heap after opening the slots in turn. *)
Fixpoint opens (slots : seq nat) (h h' : heap) : Prop :=
  match slots with
  | [::] => h' = h
  | s :: rest =>
      opens rest (set_heap h open_pre.opened_loc
        (rcons (get_heap h open_pre.opened_loc) s)) h'
  end.

(** The game is ready to open the slots: committed, revealed and open. *)
Definition opens_ready (xs : seq (bytes 16)) (slots : seq nat) (h : heap) :
    Prop :=
  get_heap h open_pre.done_loc = false /\
  get_heap h open_pre.initialized_loc = true /\
  get_heap h open_pre.revealed_loc = true /\
  get_heap h open_pre.targets_loc = xs /\
  size xs = size slh_fors_ts /\
  all (fun j => j < size xs) slots.

Lemma r_sim_open_rhs {B : choiceType} (xs : seq (bytes 16))
    (c0 : raw_code B) (post : postcond B B) slots :
  forall (pre : precond) (k : chList dspr.node -> raw_code B),
  (forall s0 s1, pre (s0, s1) -> opens_ready xs slots s1) ->
  ⊢ ⦃ λ '(s0, s1), exists s1', pre (s0, s1') /\ opens slots s1' s1 ⦄
    c0 ≈ k [seq nth (zeros 16) xs s | s <- slots] ⦃ post ⦄ ->
  ⊢ ⦃ λ '(s0, s1), pre (s0, s1) ⦄ c0 ≈ (r ← sim_open_lnk slots ;; k r) ⦃ post ⦄.
Proof.
elim: slots => [|s rest ih] pre k hready hmain.
- (* nothing to open *)
  eapply rpre_weaken_rule; first exact: hmain.
  by move=> s0 s1 hp; exists s1.
- rewrite /sim_open_lnk -/sim_open_lnk /fors_oopen_body.
  eapply (r_fact (size xs = size slh_fors_ts /\ s < size xs /\
      all (fun j => j < size xs) rest)).
  { move=> s0 s1 hp.
    have [_ [_ [_ [_ [hsz hall]]]]] := hready _ _ hp.
    move: hall => /= /andP [hs hr].
    by split. }
  move=> [hsz [hlt hrest]].
  rewrite bind_assoc.
  eapply (r_get_bind_rhs open_pre.done_loc false pre); first by
    move=> a b hp; exact: (hready _ _ hp).1.
  rewrite (assert_true _ (~~ false) _ erefl).
  eapply (r_get_bind_rhs open_pre.initialized_loc true pre); first by
    move=> a b hp; exact: (hready _ _ hp).2.1.
  rewrite (assert_true _ true _ erefl).
  eapply (r_get_bind_rhs open_pre.revealed_loc true pre); first by
    move=> a b hp; exact: (hready _ _ hp).2.2.1.
  rewrite (assert_true _ true _ erefl).
  eapply (r_get_bind_rhs open_pre.targets_loc xs pre); first by
    move=> a b hp; exact: (hready _ _ hp).2.2.2.1.
  have [t ht] := target_at_nth xs s hsz hlt.
  rewrite ht.
  cbv iota.
  eapply (@r_get_remember_rhs _ _ open_pre.opened_loc _ _ pre) => o.
  eapply (r_put_bind_rhs open_pre.opened_loc (rcons o s)
    (fun '(a, b) => (pre ⋊ rem_rhs open_pre.opened_loc o) (a, b))
    (fun '(a, b) => exists b', (pre ⋊ rem_rhs open_pre.opened_loc o) (a, b') /\
        b = set_heap b' open_pre.opened_loc (rcons o s))).
  { by move=> a b hp; exists b. }
  cbn [bind].
  rewrite bind_assoc.
  eapply (ih (fun '(a, b) => exists b',
      (pre ⋊ rem_rhs open_pre.opened_loc o) (a, b') /\
      b = set_heap b' open_pre.opened_loc (rcons o s))
    (fun r => k (nth (zeros 16) xs s :: r))).
  - (* the remaining slots are still ready *)
    move=> a b [b' [[hp ho] ->]].
    have [hd [hi [hr [hT [hsz' _]]]]] := hready _ _ hp.
    rewrite /opens_ready.
    split.
    { rewrite get_set_heap_neq; first by [].
      exact: hd. }
    split.
    { rewrite get_set_heap_neq; first by [].
      exact: hi. }
    split.
    { rewrite get_set_heap_neq; first by [].
      exact: hr. }
    split.
    { rewrite get_set_heap_neq; first by [].
      exact: hT. }
    split; first exact: hsz'.
    exact: hrest.
  - (* the opened heap is the heap after all the slots *)
    eapply rpre_weaken_rule; first exact: hmain.
    move=> a b [b' [[b'' [[hp ho] ->]] hopens]].
    exists b''.
    split; first exact: hp.
    rewrite /= .
    rewrite /rem_rhs /= in ho.
    by rewrite ho.
Qed.
