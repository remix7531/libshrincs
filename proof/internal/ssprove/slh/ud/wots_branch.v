(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.wots_branch

    The WOTS branch of the stateless forgery classifier. The success of a
    forgery whose path contains a WOTS instance that recovers the honest chain
    ends from a forged message ([slh_wf]) is bounded by the undetectability
    ladder (fifteen legs and the final hop), the preimage hop and the chain
    collision hop of the world [P], plus the residual success in the world
    [P] with the filter that excludes both events. The residual is zero:
    the exit lemma [p_exit] shows that the filter rejects every forgery of
    the keys of [P]. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  toolkit.relational_rules games.static_batch games.static_pre_batch.
From mathcomp Require Import reals.
From mathcomp.experimental_reals Require Import distr realsum.
From Shrincs Require Import spec games schemes.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs.internal.ssprove.slh Require Import params bridge.model bridge.table
  games wots.classes wots.schedule sampling.filter sampling.rhl_eq sampling.tcr_service
  sampling.kprog ud.model ud.games ud.reduction ud.tables ud.static ud.perfect
  ud.perfect_real ud.final ud.pre ud.ptcr ud.puniverse ud.pfresh ud.wf ud.base
  ud.pexit ud.pwit ud.gen_ideal ud.core ud.pinv ud.pzero.

Import PackageNotation GRing.Theory Num.Theory Order.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  ud_root ud_lookup slh_ud_game slh_p_game slh_pk_game slh_filtered_game.

(* ------------------------------------------------------------------ *)
(** ** The hop data of the chain collision hop *)

Definition ptcr_hop : slh_ptcr_hop := {|
  ph_cls := slh_wots_chain_class;
  ph_p := ud_fcap;
  ph_pin := ud_pin.1;
  ph_calls := fun pp xs keys0 => pcalls pp xs keys0;
  ph_univ := fun xs keys0 => puniv xs keys0;
  ph_wit := pwit |}.

Lemma ptcr_hop_ok : slh_ptcr_hop_ok ptcr_hop.
Proof.
split.
- move=> L xs keys0; exact: puniv_valid.
- move=> xs keys0; exact: kprog_puniv.
- exact: ud_pin_fclass.
- move=> pp xs keys0; exact: pcalls_fresh.
- move=> pp xs keys0; exact: pcalls_budget.
- move=> xs keys0 pk cm sg j m hsz _ _ hw.
  exact: (@pwit_ok xs keys0 pk cm sg j m hsz hw).
Qed.

(* ------------------------------------------------------------------ *)
(** ** The filters *)

Definition slh_wf_view_filter : slh_view_filter :=
  fun view pk cm sg => slh_wf view pk cm sg.

Definition slh_p_K (V : slh_view_filter) : slh_filter :=
  fun keys pk cm sg => V (slh_ud_view ud_fpos keys pk.1) pk cm sg.

Definition slh_wots_K1 : slh_filter := slh_p_K slh_wf_view_filter.
Definition slh_wots_K2 : slh_filter := slh_pre_hybrid pcand slh_wots_K1 false.
Definition slh_wots_K3 : slh_filter := slh_ptcr_hybrid ptcr_hop slh_wots_K2 false.

(** The filter rejects every forgery of the keys of [P]. *)
Lemma slh_wots_K3_exit xs keys0 pk cm sg :
  size xs = ud_fcap ->
  slh_wots_K3 (ud_fkeys true pk.1 xs keys0) pk cm sg = false.
Proof.
move=> hsz.
rewrite /slh_wots_K3 /slh_ptcr_hybrid /slh_wots_K2 /slh_pre_hybrid /slh_wots_K1
  /slh_p_K /slh_wf_view_filter /=.
case hwf: (slh_wf _ _ _ _) => //=.
have := @p_exit xs keys0 pk cm sg hsz hwf.
case=> [hp | hw].
- by rewrite hp.
- by rewrite hw /= andbF.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The ladder *)

#[local] Open Scope ring_scope.

Lemma pr_le_adv (G0 G1 : game slh_interface) (A : adversary slh_interface) :
  Pr' (A ∘ G0)%sep true <= Pr' (A ∘ G1)%sep true + Adv G0 G1 A.
Proof.
rewrite AdvE.
have h := ler_norm (Pr' (A ∘ G0)%sep true - Pr' (A ∘ G1)%sep true).
rewrite lerBlDl in h.
exact: h.
Qed.

Lemma pr_le_perfect (G0 G1 : game slh_interface) (A : adversary slh_interface) :
  perfect slh_interface G0 G1 ->
  Pr' (A ∘ G0)%sep true <= Pr' (A ∘ G1)%sep true.
Proof.
move=> hp.
have h := pr_le_adv G0 G1 A.
rewrite (Adv_perfect_l hp) Adv_same addr0 in h.
exact: h.
Qed.

Unset Default Goal Selector.
Lemma p_pk_perfect hedged q_s b V :
  perfect slh_interface (slh_p_game hedged q_s b V)
    (slh_pk_game hedged q_s b (slh_p_K V)).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (fun '(h0, h1) => h0 = h1)).
- ssprove_invariant.
- move=> id S T x hin.
  rewrite /slh_interface in hin.
  fmap_invert hin.
  + case: x.
    apply: (rhl_eq_l _ _ _ _ _ (slh_p_game_gen hedged q_s b V)).
    apply: (rhl_eq_r _ _ _ _ _ (slh_pk_game_gen hedged q_s b (slh_p_K V))).
    eapply rpost_weaken_rule; first apply rreflexivity_rule.
    by move=> [a h0] [b' h1] [= -> ->].
  + apply: (rhl_eq_l _ _ _ _ _ (slh_p_game_sign hedged q_s b V x)).
    apply: (rhl_eq_r _ _ _ _ _ (slh_pk_game_sign hedged q_s b (slh_p_K V) x)).
    eapply rpost_weaken_rule; first apply rreflexivity_rule.
    by move=> [a h0] [b' h1] [= -> ->].
  + apply: (rhl_eq_l _ _ _ _ _ (slh_p_game_check hedged q_s b V x)).
    apply: (rhl_eq_r _ _ _ _ _ (slh_pk_game_check hedged q_s b (slh_p_K V) x)).
    eapply rpost_weaken_rule; first apply rreflexivity_rule.
    by move=> [a h0] [b' h1] [= -> ->].
Qed.
Set Default Goal Selector "!".

Lemma chain5 {R : numDomainType} {a b c d e F Q T S A0 : R} :
  A0 <= S -> a <= b + F -> b <= c -> c <= d + Q -> d <= e + T ->
  a + A0 <= e + T + Q + F + S.
Proof.
move=> h0 h1 h2 h3 h4.
have h5 : a <= e + T + Q + F.
{ apply: le_trans h1 _.
  apply: lerD _ (lexx F).
  apply: le_trans h2 _.
  apply: le_trans h3 _.
  exact: lerD h4 (lexx Q). }
exact: lerD h5 h0.
Qed.

(** The bound of the WOTS branch: the success of the forgeries of the walk
    predicate in the real endpoint is at most the residual in the world [P]
    with the final filter plus the undetectability ladder, the preimage hop
    and the chain collision hop. *)
Theorem slh_wots_branch_bound hedged q_s (A : adversary slh_interface) :
  Pr' (A ∘ slh_filtered_game hedged q_s (slh_view_K slh_wf_view_filter))%sep true <=
  Pr' (A ∘ slh_pk_game hedged q_s true slh_wots_K3)%sep true +
  AdvOf (smtcr.SMTCR_game shrincs_thf (ph_cls ptcr_hop) (ph_p ptcr_hop))
    (A ∘ R_slh_ptcr ptcr_hop ptcr_hop_ok hedged q_s slh_wots_K2) +
  AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class ud_fcap)
    ((A ∘ R_slh_pre pcand hedged q_s slh_wots_K1)
      ∘ R_batch_pre shrincs_thf ud_pin ud_fqueries) +
  AdvOf (SMUD_game shrincs_thf slh_wots_chain_class ud_fcap)
    ((A ∘ R_slh_final hedged q_s slh_wf_view_filter)
      ∘ R_batch_ud shrincs_thf ud_pin ud_fqueries) +
  \sum_(0 <= s < ud_fpos)
    AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s) (size ud_chains))
      ((A ∘ R_slh_ud hedged q_s s slh_wf_view_filter)
        ∘ R_batch_ud shrincs_thf ud_pin (ud_queries s)).
Proof.
set V := slh_wf_view_filter.
(* real = hybrid 0 *)
apply: le_trans (pr_le_perfect _ _ _ (slh_ud_base_perfect hedged q_s V)) _.
(* hybrid 0 -> hybrid 15 *)
apply: le_trans (pr_le_adv (slh_ud_game hedged q_s 0 V)
  (slh_ud_game hedged q_s ud_fpos V) A) _.
have hl := slh_ud_ladder hedged q_s V A ud_fpos (leqnn ud_fpos).
(* hybrid 15 -> world P *)
have h15 : Pr' (A ∘ slh_ud_game hedged q_s ud_fpos V)%sep true <=
    Pr' (A ∘ slh_p_game hedged q_s true V)%sep true +
    AdvOf (SMUD_game shrincs_thf slh_wots_chain_class ud_fcap)
      ((A ∘ R_slh_final hedged q_s V)
        ∘ R_batch_ud shrincs_thf ud_pin ud_fqueries).
{ have h := pr_le_adv (slh_ud_game hedged q_s ud_fpos V)
    (slh_p_game hedged q_s true V) A.
  rewrite Adv_sym slh_ud_final_advantage in h.
  exact: h. }
(* world P -> world with the key filter *)
have hP := pr_le_perfect _ _ A (p_pk_perfect hedged q_s true V).
(* the preimage hop and the chain collision hop *)
have hpre : Pr' (A ∘ slh_pk_game hedged q_s true slh_wots_K1)%sep true <=
    Pr' (A ∘ slh_pk_game hedged q_s true slh_wots_K2)%sep true +
    AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class ud_fcap)
      ((A ∘ R_slh_pre pcand hedged q_s slh_wots_K1)
        ∘ R_batch_pre shrincs_thf ud_pin ud_fqueries).
{ have h := pr_le_adv (slh_pk_game hedged q_s true slh_wots_K1)
    (slh_pk_game hedged q_s true slh_wots_K2) A.
  rewrite (slh_pre_hop_advantage pcand hedged q_s slh_wots_K1 A) in h.
  exact: h. }
have htcr : Pr' (A ∘ slh_pk_game hedged q_s true slh_wots_K2)%sep true <=
    Pr' (A ∘ slh_pk_game hedged q_s true slh_wots_K3)%sep true +
    AdvOf (smtcr.SMTCR_game shrincs_thf (ph_cls ptcr_hop) (ph_p ptcr_hop))
      (A ∘ R_slh_ptcr ptcr_hop ptcr_hop_ok hedged q_s slh_wots_K2).
{ have h := pr_le_adv (slh_pk_game hedged q_s true slh_wots_K2)
    (slh_pk_game hedged q_s true slh_wots_K3) A.
  rewrite (slh_ptcr_hop_advantage ptcr_hop ptcr_hop_ok hedged q_s slh_wots_K2 A) in h.
  exact: h. }
have hh := chain5 hl h15 hP hpre htcr.
exact: hh.
Qed.

(** The WOTS branch for a canonical forger: the residual of the world [P]
    vanishes, because the final filter rejects every forgery of the keys of
    [P] and the state of [P] always holds such keys. *)
Corollary slh_wots_branch_canonical hedged q_s LA c vc :
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_game hedged q_s (slh_view_K slh_wf_view_filter))%sep true <=
  AdvOf (smtcr.SMTCR_game shrincs_thf (ph_cls ptcr_hop) (ph_p ptcr_hop))
    (slh_canonical_forger LA c vc ∘
      R_slh_ptcr ptcr_hop ptcr_hop_ok hedged q_s slh_wots_K2) +
  AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class ud_fcap)
    ((slh_canonical_forger LA c vc ∘ R_slh_pre pcand hedged q_s slh_wots_K1)
      ∘ R_batch_pre shrincs_thf ud_pin ud_fqueries) +
  AdvOf (SMUD_game shrincs_thf slh_wots_chain_class ud_fcap)
    ((slh_canonical_forger LA c vc ∘ R_slh_final hedged q_s slh_wf_view_filter)
      ∘ R_batch_ud shrincs_thf ud_pin ud_fqueries) +
  \sum_(0 <= s < ud_fpos)
    AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s) (size ud_chains))
      ((slh_canonical_forger LA c vc ∘ R_slh_ud hedged q_s s slh_wf_view_filter)
        ∘ R_batch_ud shrincs_thf ud_pin (ud_queries s)).
Proof.
have h := slh_wots_branch_bound hedged q_s (slh_canonical_forger LA c vc).
have hz : Pr' (slh_canonical_forger LA c vc ∘
    slh_pk_game hedged q_s true slh_wots_K3)%sep true <= 0.
{ apply: le_trans
    (pr_le_perfect _ _ _ (pinv_perfect hedged q_s slh_wots_K3
      (fun xs keys0 pk cm sg hsz => slh_wots_K3_exit xs keys0 pk cm sg hsz))) _.
  by rewrite slh_pk_false_canonical_zero. }
apply: le_trans h _.
do 3 apply: lerD _ (lexx _).
rewrite -[X in _ <= X]add0r lerD2r.
exact: hz.
Qed.
