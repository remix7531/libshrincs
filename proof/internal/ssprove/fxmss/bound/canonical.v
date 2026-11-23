(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.fxmss.bound.canonical

    The terminal bit hop and canonical-forger semantics establish the zero-success
    endpoint. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.stateful_rom games.canonical.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.fxmss Require Import
  params games digest.filtered instance bridge.adapter.
From mathcomp Require Import reals distr realsum.

(* ------------------------------------------------------------------ *)
(** ** Terminal bit hop *)

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section FinalHop.
Context (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources).

Lemma forge_keep_none_const (preassigned b : bool) (cm : shrincs_fxmss_message)
    (sg : shrincs_fxmss_bytes) :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄
    (v ← shrincs_fxmss_forge_body P preassigned keep_none cm sg ;; ret (b && v)) ≈
    (v ← shrincs_fxmss_forge_body P preassigned keep_none cm sg ;; ret false)
  ⦃ eq ⦄.

Proof.
rewrite /shrincs_fxmss_forge_body.
ssprove_code_simpl.
simpl.
eapply (rsame_head_cmd (cmd_get shrincs_fxmss_st_loc)) => sto.
ssprove_code_simpl.
simpl.
case: sto => [st|] /=.
2: {
  eapply r_transL; first exact: relational_rules.r_fail_bind_rhs.
  exact: relational_rules.r_fail_bind_rhs.
}
eapply (rsame_head_cmd (cmd_get shrincs_fxmss_done_loc)) => done.
case: done => /=.
- eapply r_transL; first exact: relational_rules.r_fail_bind_rhs.
  exact: relational_rules.r_fail_bind_rhs.
- ssprove_sync_eq.
  eapply (rsame_head_cmd (cmd_get shrincs_fxmss_log_loc)) => lg.
  eapply (rsame_head_cmd (cmd_get shrincs_fxmss_keys_loc)) => kt.
  eapply (rsame_head_cmd (cmd_get shrincs_fxmss_sd_loc)) => sd.
  eapply (rsame_head_cmd (cmd_get shrincs_fxmss_rt_loc)) => rt.
  case: (shrincs_fxmss_message_valid cm) => /=.
  2: by rewrite andbF; apply: rreflexivity_rule.
  case: (shrincs_sf_parse sg) => [[[[h r] i] fsig]|] /=.
  2: by rewrite andbF; apply: rreflexivity_rule.
  eapply (rsame_head_cmd (cmd_get shrincs_fxmss_rom_loc)) => mp.
  case: (getm mp _) => [md|] /=.
  + by rewrite /keep_none !andbF; apply: rreflexivity_rule.
  + rewrite !bind_assoc.
    eapply (rsame_head (shrincs_fxmss_digest_dist P)) => md.
    simpl.
    by rewrite /keep_none !andbF; apply: rreflexivity_rule.
Qed.

Lemma forge_reject_perfect : perfect I_forge (G_forge_reject P Q true) (G_forge_reject P
  Q false).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (fun '(h0, h1) => h0 = h1)).
{ ssprove_invariant. }
simplify_eq_rel arg.
- eapply rpost_weaken_rule; first exact: rreflexivity_rule.
  by move=> [x h0] [y h1] [= -> ->].
- eapply rpost_weaken_rule; first exact: rreflexivity_rule.
  by move=> [x h0] [y h1] [= -> ->].
- eapply rpost_weaken_rule; first exact: rreflexivity_rule.
  by move=> [x h0] [y h1] [= -> ->].
- case: arg => cm sg.
  eapply rpost_weaken_rule.
  + exact: (forge_keep_none_const true true cm sg).
  + by move=> [x h0] [y h1] [= -> ->].
Qed.

Lemma bind_true_zero (T : choice_type) (c : raw_code T)
    (k : T -> raw_code 'bool) (h : heap) :
  (forall x h', dfst (Pr_code (k x) h') true = 0) ->
  dfst (Pr_code (bind c k) h) true = 0.
Proof.
move=> hk.
rewrite Pr_code_bind dfst_dlet_commut dletE.
rewrite (eq_psum (F2 := fun _ => 0)) ?psum0 //.
by move=> [x h'] /=; rewrite hk mulr0.
Qed.

Lemma forge_keep_none_true_zero b cm sg h :
  dfst (Pr_code (resolve (G_forge_reject P Q b) shrincs_fxmss_forge_op (cm, sg)) h) true
    = 0.
Proof.
rewrite /G_forge_reject /G_forge_filtered resolve_forge.
case: b.
2: {
  apply: bind_true_zero => v h'.
  by rewrite Pr_code_ret (dmargin_dunit (false, _) fst) dunit1E.
}
change (dfst (Pr_code (bind (shrincs_fxmss_forge_body P true keep_none cm sg)
  (fun v => ret v)) h) true = 0).
rewrite bind_ret /shrincs_fxmss_forge_body Pr_code_get.
case: (get_heap h shrincs_fxmss_st_loc) => [st|] /=.
2: by rewrite Pr_code_fail /dmargin dlet_null_ext dnullE.
rewrite Pr_code_get.
case: (get_heap h shrincs_fxmss_done_loc) => /=.
1: by rewrite Pr_code_fail /dmargin dlet_null_ext dnullE.
rewrite Pr_code_put !Pr_code_get.
case: (shrincs_fxmss_message_valid cm) => /=.
2: by rewrite Pr_code_ret (dmargin_dunit (false, _) fst) dunit1E.
case: (shrincs_sf_parse sg) => [[[[ht r] i] fsig]|] /=.
2: by rewrite Pr_code_ret (dmargin_dunit (false, _) fst) dunit1E.
rewrite Pr_code_get.
case: (getm _ _) => [md|] /=.
- by rewrite /keep_none andbF Pr_code_ret
    (dmargin_dunit (false, _) fst) dunit1E.
- (* Uncached digest: sampling still returns false under keep_none. *)
  fold (@bind).
  rewrite bind_ret bind_assoc.
  apply: bind_true_zero => md h'.
  cbn [bind].
  by rewrite /keep_none andbF Pr_code_put Pr_code_ret
    (dmargin_dunit (false, _) fst) dunit1E.
Qed.

Definition terminal_forge (c : raw_code (shrincs_fxmss_message × shrincs_fxmss_bytes)) :
    raw_code 'bool :=
  ms ← c ;; opr shrincs_fxmss_forge_op ms (fun b => ret b).

Lemma keep_none_terminal_code_zero b c h :
  dfst (Pr_code (code_link (terminal_forge c) (G_forge_reject P Q b)) h) true = 0.
Proof.
rewrite /terminal_forge code_link_bind.
apply: bind_true_zero => -[cm sg] h'.
change (dfst (Pr_code
  (bind (resolve (G_forge_reject P Q b) shrincs_fxmss_forge_op (cm, sg))
    (fun v => ret v)) h') true = 0).
rewrite bind_ret.
exact: forge_keep_none_true_zero.
Qed.

Lemma keep_none_terminal_success (A : nom_package)
    (c : raw_code (shrincs_fxmss_message × shrincs_fxmss_bytes)) :
  resolve A RUN tt = terminal_forge c ->
  fseparate (loc A) (loc (G_forge_reject P Q true)) ->
  distr.mu (Pr' (A ∘ G_forge_reject P Q true)%sep) true = 0.
Proof.
move=> hrun hsep.
have hd : disj A (G_forge_reject P Q true : nom_package).
  move/fseparate_disj: hsep => hh.
  rewrite /disj.
  apply: (fdisjointSl
    (support_sub A _ (Share.nom_package_IsNominal_obligation_1 A))).
  apply: (fdisjointSr
    (support_sub (G_forge_reject P Q true : nom_package) _
      (Share.nom_package_IsNominal_obligation_1 (G_forge_reject P Q true :
        nom_package)))).
  exact: hh.
rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link hrun.
exact: keep_none_terminal_code_zero.
Qed.

Lemma forge_reject_advantage (A : nom_package)
    (VA : ValidPackage (loc A) I_forge A_export A) :
  AdvOf (G_forge_reject P Q) A = 0.
Proof.
by rewrite (Adv_perfect_l forge_reject_perfect) Adv_same.
Qed.

End FinalHop.

(* ------------------------------------------------------------------ *)
(** ** Canonical forger *)

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

(** The internal terminal interface is independent of the public adapter. *)
Definition shrincs_fxmss_terminal (A : nom_package) :=
  terminal_adversary (shrincs_fxmss_message × shrincs_fxmss_bytes)
    shrincs_fxmss_op_forge A.

Definition I_forge_prefix :=
  [interface
    [ shrincs_fxmss_op_gen ] : { shrincs_fxmss_setup ~> bytes 48 };
    [ shrincs_fxmss_op_sign ] : { shrincs_fxmss_message ~> 'option shrincs_fxmss_bytes };
    [ shrincs_fxmss_op_hash ] : { shrincs_fxmss_hmsg_input ~> 'option (bytes 32) }
  ].

Lemma forge_prefix_sub : fsubmap I_forge_prefix I_forge.
Proof.
apply fhas_fsubmap => kv hkv.
fmap_invert hkv; by fmap_solve.
Qed.

(** Prefixes can generate, sign and hash, but only the terminal call judges
    the returned candidate. *)
Definition shrincs_fxmss_internal_forger (LA : Locations)
    (c : raw_code (shrincs_fxmss_message × shrincs_fxmss_bytes))
    (vc : ValidCode LA I_forge_prefix c) : package I_forge A_export.
Proof.
notypeclasses refine [package LA;
  [ RUN.1 ] : { 'unit ~> 'bool } (_) { terminal_forge c }
].
ssprove_valid.
unfold terminal_forge.
eapply valid_bind.
- exact: valid_injectMap c forge_prefix_sub vc.
- move=> candidate.
  apply: valid_opr => [|v]; first by fmap_solve.
  exact: valid_ret.
Defined.

Lemma shrincs_fxmss_internal_forger_terminal LA c vc :
  shrincs_fxmss_terminal (shrincs_fxmss_internal_forger LA c vc).
Proof.
exists c.
by rewrite /shrincs_fxmss_internal_forger /resolve /= coerce_kleisliE.
Qed.

Lemma shrincs_fxmss_terminal_zero (A G : nom_package) :
  shrincs_fxmss_terminal A ->
  (forall candidate h,
    dfst (Pr_code (resolve G shrincs_fxmss_forge_op candidate) h) true = 0) ->
  Pr' (A ∘ G)%sep true = 0.
Proof. exact: terminal_adversary_zero. Qed.

Lemma shrincs_fxmss_forger_terminal LA c vc :
  shrincs_fxmss_terminal
    (fxmss_forger LA c vc ∘ shrincs_fxmss_rom_adapter)%sep.
Proof.
apply: (terminal_adversary_link _ _ stateful_rom.FORGE _ _ _
  (fun candidate =>
    partner ← get shrincs_fxmss_rom_partner_loc ;;
    ret (model.shrincs_fxmss_rom_embed_message partner candidate.1, candidate.2))).
- exists c. exact: sf_forger_run.
- move=> candidate.
  rewrite /shrincs_fxmss_rom_adapter /resolve /= coerce_kleisliE.
  reflexivity.
Qed.

Lemma shrincs_fxmss_terminal_reject_zero Q bit (A : nom_package) :
  shrincs_fxmss_terminal A ->
  Pr' (A ∘ G_forge_reject shrincs_fxmss_sha256 Q bit)%sep true = 0.
Proof.
move=> hA.
apply: shrincs_fxmss_terminal_zero hA _ => -[cm sg] h.
exact: forge_keep_none_true_zero.
Qed.

Lemma shrincs_fxmss_terminal_single_leg Q (A G : nom_package)
    (hA : shrincs_fxmss_terminal A) :
  Adv G (G_forge_reject shrincs_fxmss_sha256 Q true) A =
    Pr' (A ∘ G)%sep true.
Proof.
by rewrite AdvE (shrincs_fxmss_terminal_reject_zero Q true A hA)
  subr0 ger0_norm.
Qed.

Lemma shrincs_fxmss_canonical_zero (G : nom_package) LA c vc :
  (forall candidate h, dfst (Pr_code (resolve G
    (mkopsig stateful_rom.FORGE
      (stateful_rom.sf_Msg fxmss_sf_scheme × stateful_rom.sf_Sig fxmss_sf_scheme) 'bool)
    candidate) h) true = 0) ->
  Pr' (fxmss_forger LA c vc ∘ G)%sep true = 0.
Proof.
apply: terminal_adversary_zero.
exists c. exact: sf_forger_run.
Qed.

(* Keep the rejecting game folded while resolving the public adapter. *)
Local Opaque G_forge_reject.

Lemma shrincs_fxmss_canonical_reject_zero Q bit LA c vc :
  Pr' ((fxmss_forger LA c vc ∘ shrincs_fxmss_rom_adapter) ∘
    G_forge_reject shrincs_fxmss_sha256 Q bit)%sep true = 0.
Proof.
apply: shrincs_fxmss_terminal_reject_zero.
exact: shrincs_fxmss_forger_terminal.
Qed.
