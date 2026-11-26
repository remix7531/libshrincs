(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.pzero

    A canonical forger never wins the world [P] with a filter that rejects
    every forgery of the keys of [P]. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  toolkit.relational_rules games.stateful_rom.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import params bridge.model bridge.table
  games sampling.filter ud.model ud.games ud.final ud.pre ud.pinv.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma slh_check_false_zero c h :
  dfst (Pr_code (slh_filtered_check (fun _ _ _ _ => false) c) h) true = 0.
Proof.
rewrite /slh_filtered_check.
cbn [bind getSome].
rewrite !Pr_code_get.
case hs: (get_heap h slh_state_loc) => [st|];
  last by (simpl; rewrite Pr_code_fail /dmargin dlet_null_ext dnullE).
simpl.
rewrite !Pr_code_get.
case hd: (get_heap h slh_done_loc);
  first by (simpl; rewrite Pr_code_fail /dmargin dlet_null_ext dnullE).
simpl.
rewrite !Pr_code_get.
rewrite !Pr_code_put.
rewrite /slh_accept andbF.
by rewrite dPr_ret dunit1E.
Qed.

Lemma slh_pk_resolve_check hedged q_s K c :
  resolve (val (slh_pk_game hedged q_s true K))
    (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) c =
  slh_filtered_check K c.
Proof. by rewrite /resolve /slh_pk_game /= coerce_kleisliE. Qed.

Lemma slh_measure_pk_false hedged q_s c h :
  dfst (Pr_code (code_link (slh_measure c)
    (val (slh_pk_game hedged q_s true (fun _ _ _ _ => false)))) h) true = 0.
Proof.
rewrite /slh_measure code_link_bind.
apply: sf_bind_zero => candidate h'.
cbn [code_link].
rewrite bind_ret slh_pk_resolve_check.
exact: slh_check_false_zero.
Qed.

Lemma slh_pk_false_canonical_zero hedged q_s LA c vc :
  Pr' (slh_canonical_forger LA c vc ∘
    slh_pk_game hedged q_s true (fun _ _ _ _ => false))%sep true = 0.
Proof.
pose A := (slh_canonical_forger LA c vc : nom_package).
pose G := (slh_pk_game hedged q_s true (fun _ _ _ _ => false) : nom_package).
pose pi := fresh G A.
have hd : disj (pi ∙ A) G by rewrite disjC; exact: fresh_disjoint.
change (Pr' (A ∘ G)%sep true = 0).
rewrite -{1}(@rename_alpha _ A pi).
rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link.
rewrite -rename_resolve /A slh_forger_run slh_measure_rename.
exact: slh_measure_pk_false.
Qed.
