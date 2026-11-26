(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.align

    The addresses of the key schedule that carry the root of a chain in the
    hybrid [s] are exactly the previous-position block, in chain order. *)

From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table games wots.classes wots.schedule ud.model ud.games ud.disjoint
  ud.core.

#[local] Open Scope nat_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

(** The address read for the root of chain [ai] one position below the leg. *)
Definition ud_prev_addr (s : nat) (ai : shrincs_slh_coord * nat) :
    shrincs_slh_secret_address :=
  if s == 0 then shrincs_slh_wots_prf_address ai.1 ai.2
  else ud_address ai.1 ai.2 s.

Definition ud_pblk (s : nat) : seq shrincs_slh_secret_address :=
  [seq ud_prev_addr s ai | ai <- ud_chains].

Definition ud_pred (s : nat) : pred shrincs_slh_secret_address :=
  fun a => if s == 0 then ud_tag a == 5 else (ud_tag a == 7) && (a.2 == s).

Lemma ud_pblk_pred s a : a \in ud_pblk s -> ud_pred s a.
Proof.
rewrite /ud_pblk => /mapP [ai _ ->].
by rewrite /ud_pred /ud_prev_addr; case: (s == 0) => /=; rewrite ?eqxx.
Qed.

Lemma ud_pblk_succ s : ud_pblk s.+1 = ud_block s.+1.
Proof.
rewrite /ud_pblk /ud_block.
apply: eq_map => ai.
reflexivity.
Qed.

Lemma filter_nil_of (T : eqType) (p : pred T) (l : seq T) :
  (forall x, x \in l -> ~~ p x) -> [seq x <- l | p x] = [::].
Proof.
elim: l => [|y l ih] h //=.
rewrite (negbTE (h y (mem_head _ _))).
apply: ih => x hx.
apply: h.
by rewrite inE hx orbT.
Qed.

Lemma filter_id_of (T : eqType) (p : pred T) (l : seq T) :
  (forall x, x \in l -> p x) -> [seq x <- l | p x] = l.
Proof. move=> h. exact: all_filterP (introT allP h). Qed.

Lemma mem_cat_or (T : eqType) (A B : seq T) x :
  x \in A ++ B -> [|| x \in A | x \in B].
Proof. by rewrite mem_cat. Qed.

Lemma ud_hybrid_schedule_not_pred s x :
  x \in ud_hybrid_schedule s -> ~~ ud_pred s.+1 x.
Proof.
rewrite ud_hybrid_schedule_def => hx.
case/orP: (mem_cat_or _ _ _ _ hx) => h.
- have h7 := slh_secret_schedule_tag _ h.
  rewrite /ud_pred /=.
  apply/negP => /andP [e _].
  by rewrite (eqP e) eqxx in h7.
- have hp := slh_ud_schedule_pos _ _ h.
  rewrite /ud_pred /=.
  apply/negP => /andP [_ /eqP e].
  by move: hp; rewrite e => /andP [_]; rewrite ltnn.
Qed.

Local Opaque ud_hybrid_schedule ud_block ud_chains slh_secret_schedule slh_ud_schedule.

Lemma ud_hybrid_schedule_filter_succ s :
  [seq a <- slh_secret_schedule ++ slh_ud_schedule s.+1 | ud_pred s.+1 a]
  = ud_pblk s.+1.
Proof.
have hid : forall x, x \in ud_block s.+1 -> ud_pred s.+1 x.
{ move=> x hx.
  rewrite /ud_pred /=.
  by rewrite (ud_block_tag _ _ hx) (ud_block_pos _ _ hx) !eqxx. }
have h1 : [seq x <- ud_hybrid_schedule s | ud_pred s.+1 x] = [::]
  := @filter_nil_of _ (ud_pred s.+1) (ud_hybrid_schedule s) (ud_hybrid_schedule_not_pred s).
have h2 : [seq x <- ud_block s.+1 | ud_pred s.+1 x] = ud_block s.+1
  := @filter_id_of _ (ud_pred s.+1) (ud_block s.+1) hid.
have hf : [seq a <- ud_hybrid_schedule s ++ ud_block s.+1 | ud_pred s.+1 a] = ud_block s.+1.
{ exact: (eq_trans (filter_cat (ud_pred s.+1) (ud_hybrid_schedule s) (ud_block s.+1))
  (eq_trans (f_equal2 cat h1 h2) (cat0s _))). }
rewrite (ud_hybrid_schedule_succ s).
exact: (eq_trans hf (esym (ud_pblk_succ s))).
Qed.

Lemma flatten_map_flatten (A B : Type) (F : A -> seq B) (xss : seq (seq A)) :
  flatten (map F (flatten xss)) =
  flatten (map (fun xs => flatten (map F xs)) xss).
Proof.
elim: xss => [|xs xss ih] //=.
by rewrite map_cat flatten_cat ih.
Qed.
