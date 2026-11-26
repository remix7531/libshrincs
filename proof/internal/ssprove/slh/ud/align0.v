(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.align0

    The WOTS part of the key schedule lists the chain secrets in the order of
    the chains of the virtual hypertree. *)

From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table games wots.classes wots.schedule ud.model ud.games ud.disjoint
  ud.core ud.align.

#[local] Open Scope nat_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma map_flatten_ (A B : Type) (g : A -> B) (xss : seq (seq A)) :
  map g (flatten xss) = flatten (map (map g) xss).
Proof.
elim: xss => [|xs xss ih] //=.
by rewrite map_cat ih.
Qed.

Lemma slh_ud_schedule_zero : slh_ud_schedule 0 = [::].
Proof. reflexivity. Qed.

Lemma map_flatten_map (A B C : Type) (g : B -> C) (h : A -> seq B) (X : seq A) :
  map g (flatten (map h X)) = flatten (map (fun a => map g (h a)) X).
Proof. by rewrite map_flatten_ -map_comp. Qed.

Lemma flatten_map_flatten_map (A B C : Type) (F : B -> seq C) (h : A -> seq B)
    (X : seq A) :
  flatten (map F (flatten (map h X))) =
  flatten (map (fun a => flatten (map F (h a))) X).
Proof. by rewrite flatten_map_flatten -map_comp. Qed.

Lemma allpairs_flat (A B C : Type) (f : A -> B -> C) (S : seq A) (T : seq B) :
  [seq f x y | x <- S, y <- T] = flatten [seq [seq f x y | y <- T] | x <- S].
Proof. by []. Qed.

Lemma wchain (f : shrincs_slh_coord -> nat -> shrincs_slh_secret_address)
    (I : seq nat) (a : shrincs_slh_coord) :
  [seq f ai.1 ai.2 | ai <- [seq (a, i) | i <- I]] = [seq f a i | i <- I].
Proof. by rewrite -map_comp. Qed.

Lemma wlayer (l : nat) (T K I : seq nat)
    (f : shrincs_slh_coord -> nat -> shrincs_slh_secret_address) :
  flatten [seq flatten [seq [seq f (l, t, k) i | i <- I] | k <- K] | t <- T] =
  flatten [seq [seq f ai.1 ai.2 | ai <- [seq (a, i) | i <- I]] |
    a <- [seq (l, t, k) | t <- T, k <- K]].
Proof.
elim: T => [|t T ih] //=.
rewrite map_cat flatten_cat -ih.
congr (_ ++ _).
congr flatten.
rewrite -map_comp.
apply: eq_map => k.
exact: esym (wchain f I (l, t, k)).
Qed.

Lemma wpart_eq (Ls : seq nat) (Ts : nat -> seq nat) (K I : seq nat)
    (f : shrincs_slh_coord -> nat -> shrincs_slh_secret_address) :
  flatten [seq flatten [seq flatten [seq [seq f (l, t, k) i | i <- I]
    | k <- K] | t <- Ts l] | l <- Ls] =
  [seq f ai.1 ai.2 | ai <-
    flatten [seq [seq (a, i) | i <- I] | a <-
      flatten [seq [seq (l, t, k) | t <- Ts l, k <- K] | l <- Ls]]].
Proof.
symmetry.
rewrite map_flatten_map flatten_map_flatten_map.
congr flatten.
apply: eq_map => l.
exact: esym (wlayer l (Ts l) K I f).
Qed.

Lemma filter_part (T : eqType) (p : pred T) (W F : seq T) :
  (forall x, x \in W -> p x) -> (forall x, x \in F -> ~~ p x) ->
  [seq x <- W ++ F | p x] = W.
Proof.
move=> hW hF.
rewrite filter_cat.
rewrite (@filter_id_of _ p W hW) (@filter_nil_of _ p F hF).
exact: cats0.
Qed.

Lemma ud_hybrid_schedule_filter_zero :
  [seq a <- slh_secret_schedule ++ slh_ud_schedule 0 | ud_pred 0 a] = ud_pblk 0.
Proof.
rewrite slh_ud_schedule_zero cats0.
rewrite /slh_secret_schedule.
refine (eq_trans (@filter_part _ (ud_pred 0) _ _ _ _) _).
- move=> x /flatten_mapP [layer _ /flatten_mapP [tree _ /flatten_mapP [leaf _ /mapP [chain _ ->]]]].
  by rewrite /ud_pred /ud_tag /=.
- move=> x /flatten_mapP [tree _ /flatten_mapP [leaf _ /mapP [index _ ->]]].
  by rewrite /ud_pred /ud_tag /=.
- exact: (wpart_eq (iota 0 slh_layer_count)
    (fun layer => iota 0 (2 ^ (slh_xmss_height * (slh_layer_count - layer - 1))))
    (iota 0 (2 ^ slh_xmss_height)) (iota 0 slh_chain_count)
    shrincs_slh_wots_prf_address).
Qed.
