(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** Oracle simulation for the stateful route. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  toolkit.sample_seq toolkit.relational_rules chain.ud.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.fxmss Require Import params games instance
  bridge.model bridge.adapter bound.canonical bound.post_prf prf.inputs prf.schedule prf.sampling
  shape scheme leaf.known_message.
From Shrincs.internal.ssprove.slh Require Import params model.xmss bridge.table.
From Shrincs.internal.ssprove.shrincs Require Import prf.inputs prf.schedule
  prf.sampling prf.substitution prf.model prf.message prf.experiment router.split
  router.stateful.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_stateful_randomizer_sf st a m :
  ⊢ ⦃ fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_live (s0,s1) /\
      get_heap s1 shrincs_fxmss_st_loc = Some st ⦄
    shrincs_prf_randomizer (shrincs_fxmss_prf_msg_input st.1.1.1 a m) ≈
    (table ← get shrincs_fxmss_rt_loc ;;
     r ← (match getm table (a,m) with
       | Some r => ret r | None => dBytes 16 end) ;;
     #put shrincs_fxmss_rt_loc := setm table (a,m) r ;;
     ret r)
  ⦃ fun '(r0,s0) '(r1,s1) => r0 = r1 /\
      (heap_ignore shrincs_stateful_sim_private (s0,s1) /\
       shrincs_stateful_sim_live (s0,s1) /\
       get_heap s1 shrincs_fxmss_st_loc = Some st) ⦄.
Proof.
rewrite /shrincs_prf_randomizer.
eapply r_get_remember_lhs with (pre := fun '(s0,s1) =>
  heap_ignore shrincs_stateful_sim_private (s0,s1) /\
  shrincs_stateful_sim_live (s0,s1) /\
  get_heap s1 shrincs_fxmss_st_loc = Some st) => table0.
eapply r_get_remember_rhs => table1.
eapply (r_fact (getm table0 (shrincs_fxmss_prf_msg_input st.1.1.1 a m) =
  getm table1 (a,m))).
- move=> s0 s1 [[[hi [hl hs]] h0] h1].
  have hc := proj2 hl.
  rewrite /shrincs_stateful_sim_randomizers /rel_app /get_side in hc.
  cbn [fst snd] in hc.
  rewrite hs in hc.
  have he := proj1 hc a m.
  rewrite /rem_inv /get_side /= in h0 h1.
  by rewrite h0 h1 in he.
- move=> he.
  rewrite he.
  case hm: (getm table1 (a,m)) => [r|].
  + cbn [bind].
    rewrite (setmI hm).
    apply: r_put_rhs.
    apply: r_ret.
    move=> s0 s1 [s1' [[[[hi [hl hs]] h0] h1] ->]].
    rewrite /rem_inv /get_side /= in h1.
    split; first reflexivity.
    split.
    * apply: heap_ignore_set_r hi.
      by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
        /shrincs_fxmss_locs !domm_set !in_fset1U eqxx ?orbT.
    * split; last by rewrite get_set_heap_neq.
      move: hl.
      rewrite /shrincs_stateful_sim_live /inv_conj
        /shrincs_stateful_sim_keys /shrincs_stateful_sim_logs
        /shrincs_stateful_sim_sign_count /shrincs_stateful_sim_hash_count
        /shrincs_stateful_sim_flags /shrincs_stateful_sim_rom
        /shrincs_stateful_sim_randomizers /rel_app /get_side.
      cbn [fst snd].
      rewrite -h1.
      repeat match goal with | |- context[get_heap (set_heap ?h ?l ?v) ?l'] => first [rewrite (get_set_heap_eq h l v) | rewrite (get_set_heap_neq h l v l' ltac:(reflexivity))] end.
by [].

  + eapply (r_scheme_bind (dBytes 16)); first exact: prog_valid.
    move=> r.
    apply: r_put_lhs.
    apply: r_put_rhs.
    apply: r_ret.
    move=> s0 s1 [s1' [[s0' [[[[hi [hl hs]] h0] h1] ->]] ->]].
    rewrite /rem_inv /get_side /= in h0 h1.
    rewrite -h0 -h1.
    split; first reflexivity.
    split.
    * apply: heap_ignore_set_l.
      -- by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
           /shrincs_prf_locations !domm_set !in_fset1U eqxx ?orbT.
      -- apply: heap_ignore_set_r hi.
         by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
           /shrincs_fxmss_locs !domm_set !in_fset1U eqxx ?orbT.
    * split; first exact: shrincs_stateful_sim_live_randomizers_sf hs hl.
      by rewrite get_set_heap_neq.
Qed.

Lemma shrincs_stateful_sim_live_next s0 s1 table msgkey pk sp n :
  get_heap s0 shrincs_prf_st_loc = Some (table,(msgkey,(pk,(sp,n)))) ->
  shrincs_stateful_sim_live (s0,s1) ->
  shrincs_stateful_sim_live
    (set_heap s0 shrincs_prf_st_loc (Some (table,(msgkey,(pk,(sp,n.+1))))),
     set_heap s1 shrincs_fxmss_next_loc
       (get_heap s1 shrincs_fxmss_next_loc).+1).
Proof.
move=> hs.
rewrite /shrincs_stateful_sim_live /inv_conj.
move=> [[[[[[hk hl] hsc] hh] hf] hr] hc].
have hk' := shrincs_stateful_sim_keys_next s0 s1 table msgkey pk sp n hs hk.
repeat split; try exact hk'.
all: move: hl hsc hh hf hr hc.
all: rewrite /shrincs_stateful_sim_logs /shrincs_stateful_sim_sign_count
  /shrincs_stateful_sim_hash_count /shrincs_stateful_sim_flags
  /shrincs_stateful_sim_rom /shrincs_stateful_sim_randomizers /rel_app /get_side.
all: cbn [fst snd].
all: rewrite !get_set_heap_neq.
all: try reflexivity.
all: tauto.
Qed.
