(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.gen_ideal

    Generation of the ideal UD leg: the reduction linked with the ideal
    batch game stores the state of hybrid [s+1]. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.static_batch.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model bridge.table
  games wots.classes wots.schedule sampling.rhl_eq ud.model ud.games ud.tables
  ud.disjoint ud.loop ud.core ud.static ud.reduction ud.resolve.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  ud_hybrid_schedule ud_block sample_seq keys_stack dBytes.

(** Pin of the batch game: a tweak outside every leg class. *)
Definition ud_pin : th_T shrincs_thf * th_M shrincs_thf :=
  (slh_wots_pk_tweak (0, 0, 0), [::]).

Lemma ud_pin_class s : ~~ slh_wots_position_class s ud_pin.1.
Proof. by []. Qed.

Definition ud_G (s : nat) (b : bool) :=
  G_batch_ud shrincs_thf (slh_wots_position_class s) (size ud_chains) ud_pin (ud_queries s) b.

(** The batch locations are ignored; before generation they hold their
    initial values. *)
Definition ud_service_locs : Locations := batch_ud_locs shrincs_thf.

Definition ud_rel
    (sto : option (shrincs_slh_secret_table * slh_public_key))
    (bd : bool) (po : option (bytes 16)) (rv : bool) (tw : seq tweak) : Prop :=
  match sto with
  | None => [/\ bd = false, po = None, rv = false & tw = [::]]
  | Some _ => True
  end.

Definition ud_inv : precond :=
  heap_ignore ud_service_locs ⋊
  rel_app [:: (rhs, slh_state_loc); (rhs, batch_done_loc);
    (rhs, ud_pp_loc shrincs_thf); (rhs, ud_rev_loc);
    (rhs, ud_tws_loc shrincs_thf)] ud_rel.

Lemma code_link_getr' {A : choiceType} (l : Location) (k : l -> raw_code A)
    (G : raw_package) :
  code_link (getr l k) G = getr l (fun x => code_link (k x) G).
Proof. reflexivity. Qed.

Lemma code_link_putr' {A : choiceType} (l : Location) (v : l) (k : raw_code A)
    (G : raw_package) :
  code_link (putr l v k) G = putr l v (code_link k G).
Proof. reflexivity. Qed.

Lemma ud_batch_gen_link s b :
  code_link (call [ batch_gen ] : { 'unit ~> batch_output shrincs_thf } tt)
    (val (ud_G s b)) =
  (done ← get batch_done_loc ;;
   #assert ~~ done ;;
   #assert ~~ slh_wots_position_class s ud_pin.1 ;;
   ppo ← get (ud_pp_loc shrincs_thf) ;;
   pp ← match ppo with
        | Some pp => ret pp
        | None => pp ← th_dPP shrincs_thf ;;
                  #put (ud_pp_loc shrincs_thf) := Some pp ;; ret pp
        end ;;
   ys ← batch_loop shrincs_thf
     (batch_ud_local shrincs_thf (slh_wots_position_class s) (size ud_chains) b pp)
     (ud_queries s) ;;
   #put ud_rev_loc := true ;;
   #put batch_done_loc := true ;;
   ret (pp, ys)).
Proof.
rewrite /ud_G.
cbn [code_link].
rewrite bind_ret.
rewrite /resolve /G_batch_ud /= coerce_kleisliE.
reflexivity.
Qed.

Lemma ud_inv_get l : l.1 \notin domm ud_service_locs -> get_pre_cond l ud_inv.
Proof. move=> hl h0 h1 [he _]. exact: he l hl. Qed.

Lemma rhl_assoc_r {A B C D E : choiceType} (P : precond) (Q : postcond D E)
    (l : raw_code D) (c : raw_code A) (f : A -> raw_code B)
    (g : B -> raw_code E) :
  ⊢ ⦃ P ⦄ l ≈ bind c (fun a => bind (f a) g) ⦃ Q ⦄ ->
  ⊢ ⦃ P ⦄ l ≈ bind (bind c f) g ⦃ Q ⦄.
Proof. by rewrite bind_assoc. Qed.

Lemma rhl_assoc_l {A B C D E : choiceType} (P : precond) (Q : postcond D E)
    (c : raw_code A) (f : A -> raw_code B) (g : B -> raw_code D)
    (r : raw_code E) :
  ⊢ ⦃ P ⦄ bind c (fun a => bind (f a) g) ≈ r ⦃ Q ⦄ ->
  ⊢ ⦃ P ⦄ bind (bind c f) g ≈ r ⦃ Q ⦄.
Proof. by rewrite bind_assoc. Qed.

Lemma rhl_ret_r {A B : choiceType} {C : choiceType} (P : precond)
    (Q : postcond A C) (l : raw_code A) (x : B) (k : B -> raw_code C) :
  ⊢ ⦃ P ⦄ l ≈ k x ⦃ Q ⦄ -> ⊢ ⦃ P ⦄ l ≈ bind (ret x) k ⦃ Q ⦄.
Proof. move=> h. exact: h. Qed.

Lemma ud_service_tws : (ud_tws_loc shrincs_thf).1 \in domm ud_service_locs.
Proof.
by rewrite /ud_service_locs /batch_ud_locs; apply: fhas_in; fmap_solve.
Qed.

Lemma ud_service_rev : ud_rev_loc.1 \in domm ud_service_locs.
Proof.
by rewrite /ud_service_locs /batch_ud_locs; apply: fhas_in; fmap_solve.
Qed.

Lemma ud_service_done : batch_done_loc.1 \in domm ud_service_locs.
Proof.
by rewrite /ud_service_locs /batch_ud_locs; apply: fhas_in; fmap_solve.
Qed.

Lemma heap_ignore_set_both (L : Locations) (l : Location) (v : l) h0 h1 :
  l.1 \notin domm L -> heap_ignore L (h0, h1) ->
  heap_ignore L (set_heap h0 l v, set_heap h1 l v).
Proof.
move=> hl hi l' hl'.
case: (eqVneq l'.1 l.1) => [e|ne].
- rewrite /get_heap /set_heap !setmE.
  have e' : (l'.1 == l.1) by apply/eqP.
  by rewrite e'.
- rewrite !get_set_heap_neq //.
  exact: hi.
Qed.

(** After generation the relation on the service locations is vacuous. *)
Lemma ud_inv_some h0 h1 st :
  heap_ignore ud_service_locs (h0, h1) ->
  get_heap h1 slh_state_loc = Some st ->
  ud_inv (h0, h1).
Proof.
move=> hi hs.
split; first exact: hi.
rewrite /rel_app /=.
by rewrite hs.
Qed.

Definition ud_gen_k s pp (keys : shrincs_slh_secret_table) :
    raw_code slh_public_key :=
  #put slh_state_loc := Some (keys, (pp, ud_root s.+1 (ud_lookup keys) keys pp)) ;;
  ret (pp, ud_root s.+1 (ud_lookup keys) keys pp).

Lemma ud_ideal_gen_bind s pp :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (keys ← (xs ← sample_seq (dBytes 16) (size ud_chains) ;;
             keys0 ← slh_sample_keys (ud_hybrid_schedule s) ;;
             ret (keys_stack (ud_block s.+1) xs keys0)) ;;
     ud_gen_k s pp keys)
  ≈ (keys ← slh_sample_keys (slh_secret_schedule ++ slh_ud_schedule s.+1) ;;
     ud_gen_k s pp keys)
  ⦃ eq ⦄.
Proof. exact: ud_ideal_core_rev_bind. Qed.

Local Opaque ud_root ud_lookup.

Lemma slh_ud_gen_ideal s (hlt : s < 256) :
  ⊢ ⦃ ud_inv ⦄
    slh_ud_gen_body s.+1
  ≈ code_link (slh_ud_red_gen s) (val (ud_G s false))
  ⦃ λ '(x, h0) '(y, h1), x = y /\ ud_inv (h0, h1) ⦄.
Proof.
unfold slh_ud_gen_body, slh_ud_red_gen.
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
    rewrite code_link_bind ud_batch_gen_link.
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
         exact: (ud_pin_class s).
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
            ** eapply r_transL; first exact: (ud_ideal_gen_bind s pp).
               apply: rhl_ret_r.
               eapply rhl_assoc_r.
               eapply rhl_assoc_l.
               have hloop := ud_loop_sampling (slh_wots_position_class s) ud_service_locs
                 ud_service_tws (size ud_chains) false pp (ud_queries s) [::]
                 (ud_queries_class s) (ud_queries_uniq_pmap s hlt)
                 (ud_queries_budget s).
               rewrite (size_queries s) in hloop.
               eapply r_bind.
               --- eapply rpre_weaken_rule; first exact: hloop.
                   by move=> h0 h1 [hi hd hr ht].
               --- move=> xs ys.
                   apply: rpre_hypothesis_rule => h0 h1 [hp [hsz hy]].
                   have hys : ys = xs.
                   { rewrite hy.
                     exact: ud_answers_ideal _ _ _ (etrans hsz (esym (size_queries s))). }
                   subst ys.
                   rewrite hys.
                   eapply rpre_weaken_rule with (pre := fun '(a0, a1) =>
                     heap_ignore ud_service_locs (a0, a1)); last first.
                   { move=> a0 a1 [e0 e1].
                     move: hp => [hi _].
                     rewrite /= in e0 e1.
                     rewrite e0 e1.
                     exact: hi. }
                   eapply rhl_assoc_l.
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
                           (slh_secret_schedule ++ slh_ud_schedule s))).
                       rewrite -(ud_hybrid_schedule_def s).
                       eapply (@r_scheme_bind shrincs_slh_secret_table
                         slh_public_key (slh_sample_keys (ud_hybrid_schedule s)));
                         first exact: slh_sample_keys_valid.
                       move=> keys0.
                       rewrite code_link_putr'.
                       rewrite /ud_gen_k /ud_install /=.
                       apply: r_put_vs_put.
                       apply: r_ret => h0' h1' hi.
                       split; first reflexivity.
                       move: hi; rewrite /set_lhs /set_rhs /=.
                       move=> [s1 [[s0 [hi' e0]] e1]].
                       rewrite e0 e1.
                       apply: ud_inv_some.
                       --- apply: heap_ignore_set_both _ hi'.
                           by rewrite /ud_service_locs /batch_ud_locs; fmap_solve.
                       --- exact: get_set_heap_eq.
Unshelve.
all: exact: (nat : choiceType).
Qed.
