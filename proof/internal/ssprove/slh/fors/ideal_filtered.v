(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.ideal_filtered

    The ideal-key endpoint at the real bit has the terminal check of the
    filtered endpoint that accepts every forgery: it reads the same state and
    aborts in the same cases. Hence its success against a canonical forger is
    the success against that filtered endpoint. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  toolkit.relational_rules.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import params games bridge.model
  bridge.table fors.coverage fors.cover fors.cover_ideal fors.cover_hop
  fors.filtered_itsr fors.filtered_pr fors.forger_form.
From Shrincs.internal.ssprove.slh.sampling Require Import filter.
From Shrincs.internal.ssprove.shrincs Require Import router.stateless.
From extructures Require Import fperm.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Lemma pr_code_bind_fail (B C : choice_type) (k : B -> raw_code C) (h : heap) :
  Pr_code (bind (@fail B) k) h = Pr_code (@fail C) h.
Proof.
rewrite /fail.
cbn [bind].
rewrite !Pr_code_sample.
apply: distr_ext => z.
by rewrite !dlet_null.
Qed.

Lemma slh_forge_pr_code candidate (h : heap) :
  Pr_code (slh_forge_body true candidate) h =
  Pr_code (slh_filtered_check (fun _ _ _ _ => true) candidate) h.
Proof.
rewrite /slh_forge_body /slh_check_body /slh_filtered_check /slh_accept.
cbn [bind].
rewrite !Pr_code_get.
case hs: (get_heap h slh_state_loc) => [st|].
- cbn [isSome].
  rewrite !assertD_true.
  cbn [bind].
  rewrite !Pr_code_get.
  case hd: (get_heap h slh_done_loc).
  + cbn [negb].
    rewrite !assertD_false.
    exact: pr_code_bind_fail.
  + cbn [negb].
    rewrite !assertD_true.
    cbn [bind].
    rewrite !Pr_code_get.
    cbn [bind].
    rewrite !Pr_code_put.
    cbn [bind].
    rewrite !Pr_code_ret.
    by rewrite andbT.
- cbn [isSome].
  rewrite !assertD_false.
  exact: pr_code_bind_fail.
Qed.

Lemma slh_filtered_ideal_perfect hedged q_s :
  perfect slh_interface
    (slh_filtered_game hedged q_s (fun _ _ _ _ => true))
    (slh_ideal_eucma_game hedged q_s true).
Proof.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (fun '(h0, h1) => h0 = h1)).
- by ssprove_invariant.
simplify_eq_rel arg.
1,2: eapply rpost_weaken_rule; first exact: rreflexivity_rule.
1,2: by move=> [a s0] [b s1] [-> ->].
eapply (r_pr_code_rhs _ _ _ _ (slh_filtered_check (fun _ _ _ _ => true) arg)).
- move=> h0 h1 _.
  exact: slh_forge_pr_code.
- eapply rpost_weaken_rule; first exact: rreflexivity_rule.
  by move=> [a s0] [b s1] [-> ->].
Qed.

(** The success against the ideal-key endpoint is the success against the
    filtered endpoint that accepts every forgery. *)
Theorem slh_ideal_filtered_pr hedged q_s LA c vc :
  Pr' (slh_canonical_forger LA c vc ∘ slh_ideal_eucma_game hedged q_s true)%sep
    true =
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_game hedged q_s (fun _ _ _ _ => true))%sep true.
Proof.
pose A := (slh_canonical_forger LA c vc : nom_package).
have VA : ValidPackage (loc A) slh_interface A_export A by exact _.
by rewrite (@perfect_Pr slh_interface _ _ A VA
  (slh_filtered_ideal_perfect hedged q_s)).
Qed.

(** The stateless term of the composition bound as the success of a canonical
    forger against the filtered endpoint that accepts every forgery. *)
Theorem slh_stateless_term hedged q_s q_h L c vc :
  exists LA c' (vc' : ValidCode LA slh_prefix c'),
    AdvOf (slh_ideal_eucma_game hedged q_s)
      (shrincs_forger false L c vc ∘ shrincs_R_stateless hedged q_s q_h)%sep =
    Pr' (slh_canonical_forger LA c' vc' ∘
      slh_filtered_game hedged q_s (fun _ _ _ _ => true))%sep true.
Proof.
have [LA [c' [vc' e]]] := slh_stateless_forger_form hedged q_s q_h L c vc.
exists LA, c', vc'.
rewrite e.
rewrite (slh_advantage_success hedged q_s LA c' vc').
exact: slh_ideal_filtered_pr.
Qed.
