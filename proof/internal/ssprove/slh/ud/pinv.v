(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.pinv

    The state of the world [P] always holds keys of the form of the final
    hybrid: [ud_fkeys true pp xs keys0] for samples [xs] of the right length.
    The invariant is carried through generation, signing and checking of the
    games with a filter, so a filter that rejects every forgery of these keys
    rejects every forgery of the game. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs.internal.ssprove.slh Require Import params bridge.model bridge.table
  games sampling.filter sampling.rhl_eq ud.model ud.games ud.tables ud.gen_ideal ud.final ud.pre
  ud.perfect ud.gen_real.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  ud_root ud_lookup keys_stack sample_seq dBytes.

Definition pinv_rel
    (sto : option (shrincs_slh_secret_table * slh_public_key)) : Prop :=
  match sto with
  | None => True
  | Some st =>
      exists xs keys0, size xs = ud_fcap /\
        st.1 = ud_fkeys true st.2.1 xs keys0
  end.

Definition pinv : precond :=
  fun '(h0, h1) => h0 = h1 /\ pinv_rel (get_heap h0 slh_state_loc).

Lemma pinv_get l : get_pre_cond l pinv.
Proof. by move=> h0 h1 [-> _]. Qed.

Lemma pinv_put (l : Location) (v : l) :
  slh_state_loc.1 != l.1 -> put_pre_cond l v pinv.
Proof.
move=> hl h0 h1 [he hr].
subst h1.
split; first by [].
by rewrite (get_set_heap_neq h0 l v slh_state_loc hl).
Qed.

Lemma slh_state_in_locations : slh_state_loc.1 \in domm slh_locations.
Proof.
have h : fhas slh_locations slh_state_loc by rewrite /slh_locations; fmap_solve.
rewrite mem_domm.
rewrite /fhas /slh_state_loc /mkloc /= in h.
rewrite /slh_state_loc /mkloc /=.
by move: h; case: (slh_locations 3100).
Qed.

Lemma pinv_initial : pinv (empty_heap, empty_heap).
Proof. by split. Qed.

Lemma pinv_sign_stable hedged q_s cm :
  code_stable pinv (slh_ud_sign_body ud_fpos hedged q_s cm).
Proof.
rewrite /slh_ud_sign_body /slh_ud_sign_rest.
simpl.
split; first exact: pinv_get.
move=> sto.
case: sto => [st|]; last by [].
simpl.
split; first exact: pinv_get.
move=> done.
case: done; first by [].
simpl.
split; first exact: pinv_get.
move=> count.
case: (count < q_s); last by [].
simpl.
split; first (apply: pinv_put; done).
split; first exact: pinv_get.
move=> log.
split; first (apply: pinv_put; done).
case: (slh_message_valid cm); last by [].
apply: code_stable_bind.
- case: hedged.
  + apply: (code_stable_valid emptym).
    * by move=> l /fhas_empty.
    * by move=> l v /fhas_empty.
  + by [].
- move=> random.
  split; first exact: pinv_get.
  move=> table.
  case: (table _) => [R|]; first by [].
  apply: code_stable_bind.
  + simpl.
    do 16 move=> ?.
    split; first (apply: pinv_put; done).
    by [].
  + by [].
Qed.

Lemma pinv_put_state pp xs keys0 :
  size xs = ud_fcap ->
  put_pre_cond slh_state_loc
    (Some (ud_fkeys true pp xs keys0,
      (pp, ud_root ud_fpos (ud_lookup (ud_fkeys true pp xs keys0))
        (ud_fkeys true pp xs keys0) pp)))
    pinv.
Proof.
move=> hsz h0 h1 [he hr].
subst h1.
split; first by [].
rewrite get_set_heap_eq.
by exists xs, keys0.
Qed.

Unset Default Goal Selector.
Lemma pinv_gen :
  ⊢ ⦃ λ '(h0, h1), pinv (h0, h1) ⦄
    slh_p_gen_body true ≈ slh_p_gen_body true
  ⦃ λ '(x, h0) '(y, h1), x = y /\ pinv (h0, h1) ⦄.
Proof.
rewrite /slh_p_gen_body.
eapply (rsame_head_cmd_alt (cmd_get slh_state_loc));
  first exact: cmd_get_preserve_pre (pinv_get _).
move=> st.
apply: r_assertD_same => e.
eapply (rsame_head_cmd_alt (cmd_get slh_done_loc));
  first exact: cmd_get_preserve_pre (pinv_get _).
move=> done.
apply: r_assertD_same => e'.
eapply (@r_scheme_bind (bytes 16) slh_public_key (dBytes 16));
  first exact: sample_bytes_valid.
move=> pp.
eapply r_bind; first exact: (r_sample_seq_size pinv ud_fcap).
move=> xs xs'.
apply: rpre_hypothesis_rule => h0 h1 [hx [hsz hP]].
subst xs'.
eapply rpre_weaken_rule with (pre := fun '(s0, s1) => pinv (s0, s1));
  last by (move=> s0 s1 [e0 e1]; rewrite /= in e0 e1; rewrite e0 e1; exact: hP).
eapply (@r_scheme_bind shrincs_slh_secret_table slh_public_key
  (slh_sample_keys slh_secret_schedule)); first exact: slh_sample_keys_valid.
move=> keys0.
rewrite /ud_fk.
eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _)
  (cmd_put slh_state_loc (Some (ud_fkeys true pp xs keys0,
    (pp, ud_root ud_fpos (ud_lookup (ud_fkeys true pp xs keys0))
      (ud_fkeys true pp xs keys0) pp)))));
  first exact: cmd_put_preserve_pre (pinv_put_state pp xs keys0 hsz).
move=> [].
apply: r_ret => s0 s1 hs.
by split.
Qed.
Set Default Goal Selector "!".

Lemma pinv_syncs l : ProvenBy (syncs l) pinv.
Proof. by move=> [h0 h1] [-> _]. Qed.

Unset Default Goal Selector.
Lemma pinv_check (K : slh_filter) c :
  (forall xs keys0 pk cm sg, size xs = ud_fcap ->
    K (ud_fkeys true pk.1 xs keys0) pk cm sg = false) ->
  ⊢ ⦃ λ '(h0, h1), pinv (h0, h1) ⦄
    slh_filtered_check K c ≈
    slh_filtered_check (fun _ _ _ _ => false) c
  ⦃ λ '(x, h0) '(y, h1), x = y /\ pinv (h0, h1) ⦄.
Proof.
move=> hK.
rewrite /slh_filtered_check.
eapply (@r_get_vs_get_remember_lhs _ _ slh_state_loc _ _ pinv _ (pinv_syncs _)).
move=> v.
apply: rpre_hypothesis_rule => h0 h1 [[hp hr] hv].
have hF : pinv_rel v by rewrite -hv; exact: hr.
eapply rpre_weaken_rule with (pre := fun '(s0, s1) => pinv (s0, s1));
  last by (move=> s0 s1 [e0 e1]; rewrite /= in e0 e1; rewrite e0 e1; exact: (conj hp hr)).
apply: r_assertD_same => vSome.
eapply (rsame_head_cmd_alt (cmd_get slh_done_loc));
  first exact: cmd_get_preserve_pre (pinv_get _).
move=> done.
apply: r_assertD_same => e'.
eapply (rsame_head_cmd_alt (cmd_get slh_log_loc));
  first exact: cmd_get_preserve_pre (pinv_get _).
move=> log.
eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _)
  (cmd_put slh_done_loc true));
  first exact: cmd_put_preserve_pre
    (pinv_put slh_done_loc true (isT : slh_state_loc.1 != slh_done_loc.1)).
move=> [].
apply: r_ret => s0 s1 hs.
split; last exact: hs.
rewrite /slh_accept.
clear hv hr.
move: hF vSome.
case: v => [st|] // [xs [keys0 [hsz hk]]] _ /=.
rewrite hk (hK xs keys0 st.2 c.1 c.2 hsz).
by [].
Qed.
Set Default Goal Selector "!".

Unset Default Goal Selector.
Lemma pinv_perfect hedged q_s (K : slh_filter) :
  (forall xs keys0 pk cm sg, size xs = ud_fcap ->
    K (ud_fkeys true pk.1 xs keys0) pk cm sg = false) ->
  perfect slh_interface (slh_pk_game hedged q_s true K)
    (slh_pk_game hedged q_s true (fun _ _ _ _ => false)).
Proof.
move=> hK.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ pinv).
- split.
  + move=> s1 s2; split.
    * move=> hi l _ _; exact: pinv_get l s1 s2 hi.
    * move=> hi l v h1 h2.
      apply: (pinv_put l v) => //.
      apply/negP => /eqP e.
      move: h1; rewrite -e => /negP; apply.
      rewrite /slh_pk_game /=.
      exact: slh_state_in_locations.
  + exact: pinv_initial.
- move=> id S T x hin.
  rewrite /slh_interface in hin.
  fmap_invert hin.
  + case: x.
    apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_gen hedged q_s true K)).
    apply: (rhl_eq_r _ _ _ _ _ (slh_pk_game_gen hedged q_s true _)).
    exact: pinv_gen.
  + apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_sign hedged q_s true K x)).
    apply: (rhl_eq_r _ _ _ _ _ (slh_pk_game_sign hedged q_s true _ x)).
    exact: (r_code_stable pinv _ (pinv_sign_stable hedged q_s x)).
  + apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_check hedged q_s true K x)).
    apply: (rhl_eq_r _ _ _ _ _ (slh_pk_game_check hedged q_s true _ x)).
    exact: (pinv_check K x hK).
Qed.
Set Default Goal Selector "!".
