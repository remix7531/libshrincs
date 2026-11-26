(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.real_inv

    The relational invariant of the real UD leg. The hybrid [s] holds a key
    table [kG], the reduction holds a table [kR] with the same public key; the
    tables agree in the sense of [ud.agree]. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  games.static_batch.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address model.fors
  bridge.model bridge.table games wots.classes wots.schedule sampling.rhl_eq
  ud.model ud.games ud.reduction ud.resolve ud.agree ud.state_agree ud.gen_ideal.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition ud_agree_full (s : nat) (kG kR : shrincs_slh_secret_table)
    (pk : slh_public_key) : Prop :=
  [/\ s < slh_chain_base.-1,
      (forall a i, getm kR (shrincs_slh_fors_prf_address a i) =
        getm kG (shrincs_slh_fors_prf_address a i)) &
      all_agree s pk.1 (ud_lookup kG) (ud_lookup kR) kG kR].

Definition ud_rel_real (s : nat)
    (stL stR : option (shrincs_slh_secret_table * slh_public_key))
    (bd : bool) (po : option (bytes 16)) (rv : bool) (tw : seq tweak) : Prop :=
  match stR with
  | None => [/\ stL = None, bd = false, po = None, rv = false & tw = [::]]
  | Some (kR, pk) => exists kG,
      stL = Some (kG, pk) /\ ud_agree_full s kG kR pk
  end.

(** The state and the batch locations are ignored by the heap equality. *)
Definition ud_real_locs : Locations :=
  [fmap slh_state_loc; batch_done_loc; ud_pp_loc shrincs_thf;
    ud_rev_loc; ud_tws_loc shrincs_thf].

Definition ud_inv_real (s : nat) : precond :=
  heap_ignore ud_real_locs ⋊
  rel_app [:: (lhs, slh_state_loc); (rhs, slh_state_loc);
    (rhs, batch_done_loc); (rhs, ud_pp_loc shrincs_thf);
    (rhs, ud_rev_loc); (rhs, ud_tws_loc shrincs_thf)] (ud_rel_real s).

Lemma ud_real_get s l :
  l.1 \notin domm ud_real_locs -> get_pre_cond l (ud_inv_real s).
Proof. move=> hl h0 h1 [he _]. exact: he l hl. Qed.

Lemma ud_real_put s (l : Location) (v : l) :
  l.1 \notin [:: 3100; 1100; 64; 66; 65] ->
  put_pre_cond l v (ud_inv_real s).
Proof.
move=> hl.
rewrite /ud_inv_real.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
apply: put_pre_cond_rel_app.
change (l.1 \notin [:: 3100; 3100; 1100; 64; 66; 65]).
move: hl.
rewrite !inE.
by case: (l.1 == 3100).
Qed.

Lemma ud_sign_rest_stable s hedged q_s cm pk signf :
  code_stable (ud_inv_real s) (slh_ud_sign_rest hedged q_s cm pk signf).
Proof.
rewrite /slh_ud_sign_rest.
simpl.
split; first (apply: ud_real_get; rewrite /ud_real_locs; fmap_solve).
move=> done.
case: done; first by [].
simpl.
split; first (apply: ud_real_get; rewrite /ud_real_locs; fmap_solve).
move=> count.
case: (count < q_s); last by [].
simpl.
split; first (apply: ud_real_put; done).
split; first (apply: ud_real_get; rewrite /ud_real_locs; fmap_solve).
move=> log.
split; first (apply: ud_real_put; done).
case: (slh_message_valid cm); last by [].
apply: code_stable_bind.
- case: hedged.
  + apply: (code_stable_valid emptym).
    * by move=> l /fhas_empty.
    * by move=> l v /fhas_empty.
  + by [].
- move=> random.
  split; first (apply: ud_real_get; rewrite /ud_real_locs; fmap_solve).
  move=> table.
  case: (table _) => [R|]; first by [].
  apply: code_stable_bind.
  + simpl.
    do 16 move=> ?.
    split; first (apply: ud_real_put; done).
    by [].
  + by [].
Qed.

Lemma ud_sign_real_sim s hedged q_s V cm (G : raw_package) :
  ⊢ ⦃ λ '(s0, s1), ud_inv_real s (s0, s1) ⦄
    resolve (slh_ud_game hedged q_s s V)
      (slh_SIGN, (slh_message, 'option slh_signature)) cm
    ≈ code_link (resolve (R_slh_ud hedged q_s s V)
        (slh_SIGN, (slh_message, 'option slh_signature)) cm) G
  ⦃ λ '(x, s0) '(y, s1), x = y /\ ud_inv_real s (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_sign hedged q_s s V cm)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c => code_link c G)
  (R_slh_ud_sign hedged q_s s V cm))).
have hv : ValidCode slh_locations [interface]
    (slh_ud_sign_body s.+1 hedged q_s cm).
{ rewrite /slh_ud_sign_body /slh_ud_sign_rest /slh_randomizer.
  ssprove_valid. }
rewrite (code_link_scheme _ _ _ _ hv).
rewrite /slh_ud_sign_body.
eapply r_get_remember_lhs => vL.
eapply r_get_remember_rhs => vR.
apply: rpre_hypothesis_rule => h0 h1 [[hinv hl] hr].
have hinv0 := hinv.
case: hinv => hig happ.
rewrite /rel_app /= in happ.
rewrite /rem_lhs /= in hl.
rewrite /rem_rhs /= in hr.
rewrite hl hr in happ.
case: vR happ hr => [[kR pk]|] happ hr.
- case: happ => kG [e hag].
  rewrite e in hl.
  subst vL.
  simpl.
  case: hag => hs hK hag.
  have hmodel : slh_ud_model_sign s.+1 kR pk cm = slh_ud_model_sign s kG pk cm.
  { apply: boolp.funext => R.
    exact: (@ud_model_sign_agree_state s pk.1 kG kR hs hK pk cm R erefl hag). }
  have hrest : slh_ud_sign_rest hedged q_s cm pk (slh_ud_model_sign s.+1 kR pk cm) =
    slh_ud_sign_rest hedged q_s cm pk (slh_ud_model_sign s kG pk cm).
  { by rewrite hmodel. }
  rewrite hmodel.
  have hst := r_code_stable (ud_inv_real s)
    (slh_ud_sign_rest hedged q_s cm pk (slh_ud_model_sign s kG pk cm))
    (ud_sign_rest_stable s hedged q_s cm pk (slh_ud_model_sign s kG pk cm)).
  eapply rpre_weaken_rule; first exact: hst.
  move=> a b [e0 e1].
  rewrite /= in e0 e1.
  rewrite e0 e1.
  exact: hinv0.
- case: happ => e _ _ _ _.
  rewrite e.
  apply: r_fail.
Qed.

Lemma ud_check_rest_stable s acc :
  code_stable (ud_inv_real s) (slh_ud_check_rest acc).
Proof.
rewrite /slh_ud_check_rest.
simpl.
split; first (apply: ud_real_get; rewrite /ud_real_locs; fmap_solve).
move=> done.
case: done; first by [].
simpl.
split; first (apply: ud_real_get; rewrite /ud_real_locs; fmap_solve).
move=> log.
split; first (apply: ud_real_put; done).
by [].
Qed.

Lemma ud_accept_agree s V kG kR pk log c :
  ud_agree_full s kG kR pk ->
  slh_ud_accept s.+1 V (kR, pk) log c = slh_ud_accept s V (kG, pk) log c.
Proof.
move=> [hs hK hag].
rewrite /slh_ud_accept /=.
have hv := @ud_view_agree_state s pk.1 kG kR hs hK hag.
by rewrite hv.
Qed.

Lemma ud_check_real_sim s hedged q_s V c (G : raw_package) :
  ⊢ ⦃ λ '(s0, s1), ud_inv_real s (s0, s1) ⦄
    resolve (slh_ud_game hedged q_s s V)
      (slh_CHECK, (slh_message × slh_signature, 'bool)) c
    ≈ code_link (resolve (R_slh_ud hedged q_s s V)
        (slh_CHECK, (slh_message × slh_signature, 'bool)) c) G
  ⦃ λ '(x, s0) '(y, s1), x = y /\ ud_inv_real s (s0, s1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_check hedged q_s s V c)).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c' => code_link c' G)
  (R_slh_ud_check hedged q_s s V c))).
have hv : ValidCode slh_locations [interface] (slh_ud_check s.+1 V c).
{ rewrite /slh_ud_check /slh_ud_check_rest.
  ssprove_valid. }
rewrite (code_link_scheme _ _ _ _ hv).
rewrite /slh_ud_check.
eapply r_get_remember_lhs => vL.
eapply r_get_remember_rhs => vR.
apply: rpre_hypothesis_rule => h0 h1 [[hinv hl] hr].
have hinv0 := hinv.
case: hinv => hig happ.
rewrite /rel_app /= in happ.
rewrite /rem_lhs /= in hl.
rewrite /rem_rhs /= in hr.
rewrite hl hr in happ.
case: vR happ hr => [[kR pk]|] happ hr.
- case: happ => kG [e hag].
  rewrite e in hl.
  subst vL.
  simpl.
  have hacc : (fun log => slh_ud_accept s.+1 V (kR, pk) log c) =
    (fun log => slh_ud_accept s V (kG, pk) log c).
  { apply: boolp.funext => log.
    exact: ud_accept_agree. }
  rewrite hacc.
  have hst := r_code_stable (ud_inv_real s)
    (slh_ud_check_rest (fun log => slh_ud_accept s V (kG, pk) log c))
    (ud_check_rest_stable s _).
  eapply rpre_weaken_rule; first exact: hst.
  move=> a b [e0 e1].
  rewrite /= in e0 e1.
  rewrite e0 e1.
  exact: hinv0.
- case: happ => e _ _ _ _.
  rewrite e.
  apply: r_fail.
Qed.
