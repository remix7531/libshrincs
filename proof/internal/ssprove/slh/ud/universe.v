(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.universe

    The key schedule contains the secret and override addresses of the chains
    of the virtual hypertree only. *)

From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table games wots.classes wots.schedule ud.model ud.games ud.disjoint
  ud.align ud.align0 ud.addr_facts ud.core.

#[local] Open Scope nat_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".
Local Opaque ud_chains slh_secret_schedule slh_wots_keys.

Lemma ud_hybrid_schedule_override s a i n :
  ud_address a i n \in ud_hybrid_schedule s -> (a, i) \in ud_chains.
Proof.
rewrite ud_hybrid_schedule_def => hx.
case/orP: (mem_cat_or _ _ _ _ hx) => h.
- have h7 := slh_secret_schedule_tag _ h.
  have e : ud_tag (ud_address a i n) = 7 := erefl.
  exfalso.
  apply: (negP h7).
  by rewrite e eqxx.
- have [m hm] := ud_schedule_in_block _ _ h.
  move: hm; rewrite ud_in_block => /andP [_ hin].
  exact: hin.
Qed.

Lemma ud_hybrid_schedule_secret s a i :
  shrincs_slh_wots_prf_address a i \in ud_hybrid_schedule s -> (a, i) \in ud_chains.
Proof.
rewrite ud_hybrid_schedule_def => hx.
case/orP: (mem_cat_or _ _ _ _ hx) => h.
- have hp : shrincs_slh_wots_prf_address a i \in
    [seq x <- slh_secret_schedule ++ slh_ud_schedule 0 | ud_pred 0 x].
  { rewrite slh_ud_schedule_zero cats0.
    rewrite mem_filter.
    apply/andP; split.
    - exact: erefl.
    - exact: h. }
  have hq := hp.
  move: hq; rewrite ud_hybrid_schedule_filter_zero prf_in_pblk => /andP [_ hin].
  exact: hin.
- have [m hm] := ud_schedule_in_block _ _ h.
  exfalso.
  have hb := prf_notin_block m a i.
  by rewrite hm in hb.
Qed.
