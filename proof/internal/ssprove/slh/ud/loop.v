(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.loop

    The static challenge loop against the hidden-message sampler: the
    answers are the hashes of the hidden samples (real) or the samples
    themselves (ideal), at an arbitrary target class. Generalises the
    fixed-class loop of the FXMSS leaf ladder. *)

From Shrincs.internal.ssprove.lib Require Import
  prelude toolkit.sample_seq toolkit.relational_rules games.static_batch chain.core
  chain.ud games.scheduled_batch.
From Shrincs Require Import spec games schemes.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope nat_scope.

Local Opaque dBytes.

Fixpoint ud_answers (b : bool) (pp : bytes 16)
    (ts : seq (option tweak)) (xs : seq (bytes 16)) : seq (bytes 16) :=
  match ts, xs with
  | t :: ts', x :: xs' =>
      (if t is Some t then if b then Th pp t x else x else x) ::
        ud_answers b pp ts' xs'
  | _, _ => [::]
  end.

Lemma ud_answers_ideal pp ts xs :
  size xs = size ts -> ud_answers false pp ts xs = xs.
Proof.
elim: ts xs => [|t ts ih] [|x xs] //= [he].
by case: t => [t|] /=; rewrite ih.
Qed.

Definition ud_loop_pre (L : Locations) (tws : seq tweak) : precond :=
  fun '(h0, h1) =>
    heap_ignore L (h0, h1) /\
    get_heap h1 ud_rev_loc = false /\
    get_heap h1 (ud_tws_loc shrincs_thf) = tws.

Lemma ud_loop_pre_set (L : Locations)
    (hL : (ud_tws_loc shrincs_thf).1 \in domm L) tws tws' h0 h1 :
  ud_loop_pre L tws (h0, h1) ->
  ud_loop_pre L tws'
    (h0, set_heap h1 (ud_tws_loc shrincs_thf) tws').
Proof.
move=> [hi [hr ht]].
split.
- apply: heap_ignore_set_r hi.
  exact: hL.
- split.
  + by rewrite get_set_heap_neq.
  + exact: get_set_heap_eq.
Qed.

Section Loop.
Context (cls : tweak -> bool) (L : Locations)
  (hL : (ud_tws_loc shrincs_thf).1 \in domm L).

Lemma ud_loop_sampling p b pp ts tws :
  all cls (pmap id ts) ->
  uniq (tws ++ pmap id ts) ->
  size tws + count isSome ts <= p ->
  ⊢ ⦃ fun '(h0, h1) => ud_loop_pre L tws (h0, h1) ⦄
    sample_seq (dBytes 16) (size ts) ≈
    batch_loop shrincs_thf
      (batch_ud_local shrincs_thf cls p b pp) ts
  ⦃ fun '(xs, h0) '(ys, h1) =>
      ud_loop_pre L (tws ++ pmap id ts) (h0, h1) /\
      size xs = size ts /\ ys = ud_answers b pp ts xs ⦄.
Proof.
remember (dBytes 16) as dn eqn:hdn.
elim: ts tws => [|t ts ih] tws.
- move=> hcl hu hc.
  apply r_ret => h0 h1 hp.
  by rewrite cats0.
- cbn [size sample_seq batch_loop].
  case: t => [t|].
  + move=> /andP[hcl hcls] hu hc.
    have ht : t \notin tws.
    { move: hu; rewrite cat_uniq => /and3P[_ /hasPn hd _].
      exact: hd t (mem_head _ _). }
    have hc' : size tws < p.
    { apply: leq_trans hc.
      change (size tws < size tws + (1 + count isSome ts)).
      by rewrite addnS ltnS leq_addr. }
    rewrite /batch_ud_local bind_assoc.
    eapply r_bind_assertD_rhs; first by [].
    move=> _.
    eapply (r_get_bind_rhs ud_rev_loc false);
      first by move=> h0 h1 [_ [hr _]].
    cbv beta iota.
    eapply r_bind_assertD_rhs; first by [].
    move=> _.
    eapply (r_get_bind_rhs (ud_tws_loc shrincs_thf) tws);
      first by move=> h0 h1 [_ [_ htws]].
    cbv beta iota.
    eapply r_bind_assertD_rhs; first by [].
    move=> _.
    eapply r_bind_assertD_rhs; first by [].
    move=> _.
    eapply (r_put_bind_rhs (ud_tws_loc shrincs_thf) (rcons tws t) _
      (ud_loop_pre L (rcons tws t))).
    { move=> h0 h1 hp.
      exact: ud_loop_pre_set hL _ _ _ _ hp. }
    have hsample : (if b then x ← th_dM shrincs_thf ;;
      ret (th_eval shrincs_thf pp t x) else th_dN shrincs_thf) =
      (x ← dn ;; ret (if b then Th pp t x else x)).
    { rewrite hdn.
      clear ih.
      case: b.
      - change ((x ← (n ← dBytes 16 ;; ret (tval n)) ;; ret (Th pp t x)) =
          (x ← dBytes 16 ;; ret (Th pp t x))).
        by rewrite bind_assoc.
      - by rewrite bind_ret. }
    rewrite hsample bind_assoc.
    eapply r_scheme_bind; first exact: prog_valid.
    move=> x.
    cbn [bind].
    eapply r_bind.
    - apply: ih hcls _ _.
      + by rewrite -cats1 -catA.
      + by move: hc; rewrite /= size_rcons addSn addnS.
    - move=> xs ys.
      apply r_ret => h0 h1 [hp [hs hy]].
      split.
      + by move: hp; rewrite -cats1 -catA.
      + split; first by rewrite /= hs.
        by rewrite /= hy.
  + (* A request without a target samples a uniform head value. *)
    move=> hcl hu hc.
    change (th_dN shrincs_thf) with (dBytes 16).
    rewrite -hdn.
    eapply r_scheme_bind; first exact: prog_valid.
    move=> x.
    eapply r_bind; first exact: ih hcl hu hc.
    move=> xs ys.
    apply r_ret => h0 h1 [hp [hs hy]].
    split; first exact: hp.
    split; first by rewrite /= hs.
    by rewrite /= hy.
Qed.

End Loop.
