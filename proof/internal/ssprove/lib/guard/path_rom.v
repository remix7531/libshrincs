(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.guard.path_rom

    Protocol-abort guards for the public path-selecting ROM experiment. The
    regression adversaries ignore replies; repeated calls include executions
    stopped by the first missing-setup abort. HASH is permitted before setup.
    Separate heap lemmas test exhausted SIGN/HASH counters and a repeated
    terminal call after initialization. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common toolkit.probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.lib.games Require Import stateful_rom.

From mathcomp Require Import reals.
From mathcomp.experimental_reals Require Import distr realsum.

Import PackageNotation Shrincs.games.path_rom GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma ps_forge_false S candidate h :
  dfst (Pr_code (forge_body S false candidate) h) true = 0%R.
Proof.
unfold forge_body.
apply: sf_bind_zero => verdict h'.
by rewrite dPr_ret dunit1E.
Qed.

Lemma ps_forger_run S LA c vc :
  resolve (val (canonical_forger S LA c vc)) RUN tt = measure S c.
Proof. by rewrite /canonical_forger /resolve /= coerce_kleisliE. Qed.

Lemma ps_resolve_forge S q_s q_h b candidate :
  resolve (val (EUCMA_game S q_s q_h b))
    (mkopsig FORGE (ps_Msg S × ps_Sig S) 'bool) candidate =
  forge_body S b candidate.
Proof. by simplify_linking. Qed.

Lemma ps_measure_false S q_s q_h c h :
  dfst (Pr_code (code_link (measure S c)
    (val (EUCMA_game S q_s q_h false))) h) true = 0%R.
Proof.
rewrite /measure code_link_bind.
apply: sf_bind_zero => candidate h'.
cbn [code_link].
rewrite bind_ret ps_resolve_forge.
exact: ps_forge_false.
Qed.

Lemma ps_measure_rename S pi c :
  pi ∙ measure S c = measure S (pi ∙ c).
Proof. by rewrite /measure mcode_bind. Qed.

Lemma ps_ideal_zero S q_s q_h LA c vc :
  Pr' (canonical_forger S LA c vc ∘ EUCMA_game S q_s q_h false)%sep true = 0%R.
Proof.
pose A := (canonical_forger S LA c vc : nom_package).
pose G := (EUCMA_game S q_s q_h false : nom_package).
pose pi := fresh G A.
have hd : disj (pi ∙ A) G by rewrite disjC; exact: fresh_disjoint.
change (Pr' (A ∘ G)%sep true = 0%R).
rewrite -{1}(@rename_alpha _ A pi).
rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link.
rewrite -rename_resolve /A ps_forger_run ps_measure_rename.
exact: ps_measure_false.
Qed.

Lemma ps_advantage_success S q_s q_h LA c vc :
  AdvOf (EUCMA_game S q_s q_h) (canonical_forger S LA c vc) =
  Pr' (canonical_forger S LA c vc ∘ EUCMA_game S q_s q_h true)%sep true.
Proof.
by rewrite AdvE (ps_ideal_zero S q_s q_h LA c vc)
subr0 ger0_norm.
Qed.

Section Guards.
Context (S : path_rom_scheme) (q_s q_h : nat).

Lemma ps_gen_no_setup (sp : ps_Setup S) (answer : bool) :
  AdvOf (Shrincs.games.path_rom.EUCMA_game S q_s q_h)
    (guard_calls (GEN, (ps_Setup S, ps_Pk S)) sp 1 answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma ps_gen_over_budget (sp : ps_Setup S) (answer : bool) :
  AdvOf (Shrincs.games.path_rom.EUCMA_game S q_s q_h)
    (guard_calls (GEN, (ps_Setup S, ps_Pk S)) sp 2 answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma ps_sign_no_setup (cm : ps_Msg S × 'bool) (answer : bool) :
  AdvOf (Shrincs.games.path_rom.EUCMA_game S q_s q_h)
    (guard_calls (SIGN, (ps_Msg S × 'bool, 'option (ps_Sig S))) cm 1 answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma ps_sign_repeated_no_setup (cm : ps_Msg S × 'bool) (answer : bool) :
  AdvOf (Shrincs.games.path_rom.EUCMA_game S q_s q_h)
    (guard_calls (SIGN, (ps_Msg S × 'bool, 'option (ps_Sig S))) cm (q_s).+1 answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma ps_hash_no_setup (x : ps_Hin S) (answer : bool) :
  AdvOf (Shrincs.games.path_rom.EUCMA_game S q_s q_h)
    (guard_calls (HASH, (ps_Hin S, 'option (ps_Hout S))) x 1 answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma ps_hash_over_budget (x : ps_Hin S) (answer : bool) :
  AdvOf (Shrincs.games.path_rom.EUCMA_game S q_s q_h)
    (guard_calls (HASH, (ps_Hin S, 'option (ps_Hout S))) x (q_h).+1 answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma ps_forge_no_setup (candidate : (ps_Msg S × ps_Sig S)) (answer : bool) :
  AdvOf (Shrincs.games.path_rom.EUCMA_game S q_s q_h)
    (guard_calls (FORGE, ((ps_Msg S × ps_Sig S), 'bool)) candidate 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
rewrite /guard_repeat /= !ps_resolve_forge.
rewrite /forge_body /check_body.
by rewrite !Pr_code_get /=.
Qed.

Lemma ps_terminal_no_key bit candidate (T : choiceType) (k : bool -> raw_code T) h :
  get_heap h (ps_st_loc S) = None ->
  Pr_code (bind (forge_body S bit candidate) k) h = distr.dnull.
Proof.
move=> hn.
by rewrite /forge_body /check_body Pr_code_get hn /assertD /= Pr_code_sample dlet_null_ext.
Qed.

Lemma ps_forge_repeated_no_setup (candidate : (ps_Msg S × ps_Sig S)) (answer : bool) :
  AdvOf (Shrincs.games.path_rom.EUCMA_game S q_s q_h)
    (guard_calls (FORGE, ((ps_Msg S × ps_Sig S), 'bool)) candidate 2 answer) = 0%R.
Proof.
apply: guard_adv_eq.
change (Pr_code (bind (resolve (Shrincs.games.path_rom.EUCMA_game S q_s q_h true)
    (FORGE,((ps_Msg S × ps_Sig S),'bool)) candidate)
  (fun _ => code_link (guard_repeat (FORGE,((ps_Msg S × ps_Sig S),'bool)) candidate 1 answer)
    (Shrincs.games.path_rom.EUCMA_game S q_s q_h true))) empty_heap =
Pr_code (bind (resolve (Shrincs.games.path_rom.EUCMA_game S q_s q_h false)
    (FORGE,((ps_Msg S × ps_Sig S),'bool)) candidate)
  (fun _ => code_link (guard_repeat (FORGE,((ps_Msg S × ps_Sig S),'bool)) candidate 1 answer)
    (Shrincs.games.path_rom.EUCMA_game S q_s q_h false))) empty_heap).
rewrite !ps_resolve_forge.
by rewrite !ps_terminal_no_key.
Qed.

Lemma ps_sign_budget_abort (cm : ps_Msg S × 'bool) h st :
  get_heap h (ps_st_loc S) = Some st ->
  get_heap h ps_done_loc = false ->
  (q_s <= get_heap h ps_scnt_loc)%N ->
  Pr_code (sign_body S q_s cm) h = Pr_code fail h.
Proof.
move=> hst hd hq.
by rewrite /sign_body Pr_code_get hst Pr_code_get hd
Pr_code_get ltnNge hq.
Qed.

Lemma ps_hash_budget_abort x h st :
  get_heap h (ps_st_loc S) = Some st ->
  get_heap h ps_done_loc = false ->
  (q_h <= get_heap h ps_hcnt_loc)%N ->
  Pr_code (hash_body S q_h x) h = Pr_code fail h.
Proof.
move=> hst hd hq.
by rewrite /hash_body Pr_code_get hd
Pr_code_get ltnNge hq.
Qed.

Lemma ps_forge_budget_abort bit candidate h st :
  get_heap h (ps_st_loc S) = Some st ->
  get_heap h ps_done_loc = true ->
  Pr_code (forge_body S bit candidate) h = Pr_code fail h.
Proof.
move=> hst hd.
by rewrite /forge_body /check_body Pr_code_get hst Pr_code_get hd /= Pr_code_sample dlet_null_ext
  Pr_code_fail.
Qed.

Lemma ps_gen_invalid sp :
  ~~ ps_setup_valid S sp -> gen_body S sp = fail.
Proof. by move=> hi; rewrite /gen_body (negbTE hi). Qed.

Lemma ps_gen_twice_abort sp h st :
  get_heap h (ps_st_loc S) = Some st ->
  Pr_code (gen_body S sp) h = Pr_code fail h.
Proof.
move=> hst.
rewrite /gen_body.
case: (ps_setup_valid S sp) => //=.
by rewrite Pr_code_get hst.
Qed.

Lemma ps_sign_no_key (cm : ps_Msg S × 'bool) h :
  get_heap h (ps_st_loc S) = None ->
  Pr_code (sign_body S q_s cm) h = Pr_code fail h.
Proof. by move=> hst; rewrite /sign_body Pr_code_get hst. Qed.

(** HASH may run before GEN; any fixed number of HASH-only calls is bit-independent. *)
Lemma ps_hash_only (x : ps_Hin S) (n : nat) (answer : bool) :
  AdvOf (Shrincs.games.path_rom.EUCMA_game S q_s q_h)
    (guard_calls (HASH, (ps_Hin S, 'option (ps_Hout S))) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma ps_gen_after_forge sp h :
  get_heap h ps_done_loc = true ->
  Pr_code (gen_body S sp) h = Pr_code fail h.
Proof.
move=> hd.
rewrite /gen_body.
case: (ps_setup_valid S sp) => //=.
rewrite Pr_code_get.
case: (get_heap h (ps_st_loc S)) => [st|] //=.
by rewrite Pr_code_get hd.
Qed.

Lemma ps_sign_after_forge (cm : ps_Msg S × 'bool) h :
  get_heap h ps_done_loc = true ->
  Pr_code (sign_body S q_s cm) h = Pr_code fail h.
Proof.
move=> hd.
rewrite /sign_body Pr_code_get.
case: (get_heap h (ps_st_loc S)) => [st|] //=.
by rewrite Pr_code_get hd.
Qed.

Lemma ps_hash_after_forge x h :
  get_heap h ps_done_loc = true ->
  Pr_code (hash_body S q_h x) h = Pr_code fail h.
Proof.
move=> hd.
by rewrite /hash_body Pr_code_get hd.
Qed.

Lemma ps_forge_after_forge b candidate h :
  get_heap h ps_done_loc = true ->
  Pr_code (forge_body S b candidate) h = Pr_code fail h.
Proof.
move=> hd.
rewrite /forge_body /check_body Pr_code_get.
case: (get_heap h (ps_st_loc S)) => [st|] /=.
- by rewrite Pr_code_get hd /= Pr_code_sample dlet_null_ext Pr_code_fail.
- by rewrite Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.

End Guards.

(** Both bits execute the complete checker, including every read, parse and
    digest sample. Ignoring the returned bit gives exactly the same code. *)
Lemma ps_forge_ignore S candidate (T : choice_type) (c : raw_code T) :
  bind (forge_body S true candidate) (fun _ => c) =
  bind (forge_body S false candidate) (fun _ => c).
Proof. by rewrite /forge_body !bind_assoc. Qed.

(** Invalid admitted messages are counted and logged before refusal. *)
Lemma ps_sign_domain_refusal (S : path_rom_scheme) q_s (q : ps_Msg S × 'bool) h st :
  get_heap h (ps_st_loc S) = Some st ->
  get_heap h ps_done_loc = false ->
  (get_heap h ps_scnt_loc < q_s)%N ->
  ~~ ps_message_valid S q.1 ->
  Pr_code (sign_body S q_s q) h =
    Pr_code (ret None)
      (set_heap (set_heap h ps_scnt_loc (get_heap h ps_scnt_loc).+1)
        (ps_log_loc S) (q.1 :: get_heap h (ps_log_loc S))).
Proof.
move=> hst hd hq hm.
by rewrite /sign_body Pr_code_get hst Pr_code_get hd Pr_code_get hq
  Pr_code_put Pr_code_get get_set_heap_neq // Pr_code_put (negbTE hm).
Qed.

(** Preparation samples without heap access, then the successor is installed
    before the sole optional ROM lookup and signature completion. *)
Lemma ps_sign_transition (S : path_rom_scheme) q_s (q : ps_Msg S × 'bool) h st :
  get_heap h (ps_st_loc S) = Some st ->
  get_heap h ps_done_loc = false ->
  (get_heap h ps_scnt_loc < q_s)%N ->
  ps_message_valid S q.1 ->
  Pr_code (sign_body S q_s q) h =
  Pr_code
    ('(sk', (query, aux)) ← ps_sign_prepare S st.1 q.1 q.2 ;;
     #put ps_st_loc S := Some (sk', st.2) ;;
     md ← optional_lookup S query ;;
     ret (ps_sign_finish S aux md))
    (set_heap (set_heap h ps_scnt_loc (get_heap h ps_scnt_loc).+1)
      (ps_log_loc S) (q.1 :: get_heap h (ps_log_loc S))).
Proof.
move=> hst hd hq hm.
by rewrite /sign_body Pr_code_get hst Pr_code_get hd Pr_code_get hq
  Pr_code_put Pr_code_get get_set_heap_neq // Pr_code_put hm.
Qed.

Lemma ps_check_replay S cm sig h :
  cm \in get_heap h (ps_log_loc S) ->
  dfst (Pr_code (check_body S (cm,sig)) h) true = 0%R.
Proof.
move=> hin.
rewrite /check_body Pr_code_get.
case: (get_heap h (ps_st_loc S)) => [st|];
  last by rewrite Pr_code_fail /dmargin dlet_null_ext dnullE.
rewrite Pr_code_get.
case: (get_heap h ps_done_loc);
  first by rewrite Pr_code_fail /dmargin dlet_null_ext dnullE.
rewrite Pr_code_put Pr_code_get get_set_heap_neq //=.
case: (ps_message_valid S cm); last by rewrite dPr_ret dunit1E.
rewrite hin /=.
apply: sf_bind_zero => md h'.
by rewrite andbF dPr_ret dunit1E.
Qed.

(** Even a refused attempt on either path excludes the original message. *)
Lemma ps_return_logged (T : choice_type) (v w : T) S cm h h' :
  cm \in get_heap h (ps_log_loc S) ->
  cm \notin get_heap h' (ps_log_loc S) ->
  Pr_code (ret v) h (w,h') = 0%R.
Proof.
move=> hin hout.
rewrite Pr_code_ret dunit1E.
case: eqP => [he|he] //.
case: he => _ hh.
subst h'.
by move: hout; rewrite hin.
Qed.

Lemma ps_sign_log (S : path_rom_scheme) q_s (q : ps_Msg S × 'bool) h response h' :
  q.1 \notin get_heap h' (ps_log_loc S) ->
  Pr_code (sign_body S q_s q) h (response,h') = 0%R.
Proof.
move=> hout.
rewrite /sign_body Pr_code_get.
case: (get_heap h (ps_st_loc S)) => [st|];
  last by rewrite Pr_code_fail dnullE.
rewrite Pr_code_get.
case: (get_heap h ps_done_loc);
  first by rewrite Pr_code_fail dnullE.
rewrite Pr_code_get.
case: (get_heap h ps_scnt_loc < q_s)%N;
  last by rewrite Pr_code_fail dnullE.
rewrite Pr_code_put Pr_code_get Pr_code_put.
set h0 := set_heap _ (ps_log_loc S) _.
have hin : q.1 \in get_heap h0 (ps_log_loc S).
{ by rewrite /h0 get_set_heap_eq inE eqxx. }
case: (ps_message_valid S q.1).
- (* Preparation cannot change the log. *)
  rewrite (Pr_code_fst (prog_valid (ps_sign_prepare S _ _ _))).
  apply: dlet_at0 => [[sk' [query aux]]].
  rewrite Pr_code_put.
  set h1 := set_heap h0 (ps_st_loc S) _.
  have hin1 : q.1 \in get_heap h1 (ps_log_loc S).
  { by rewrite /h1 get_set_heap_neq. }
  case: query => [x|].
  + (* The sole ROM table may be extended, preserving the log. *)
    rewrite /optional_lookup /shared_lookup Pr_code_get.
    case: (getm (get_heap h1 (ps_rom_loc S)) x) => [md|].
    * exact: ps_return_logged hin1 hout.
    * fold (@bind).
      rewrite !bind_assoc (Pr_code_fst (prog_valid (ps_digest S))).
      apply: dlet_at0 => md.
      rewrite Pr_code_put.
      apply: ps_return_logged hout.
      by rewrite get_set_heap_neq.
  + exact: ps_return_logged hin1 hout.
- exact: ps_return_logged hin hout.
Qed.

Lemma ps_attempt_replay S q_s cm stateless h response h' sig :
  Pr_code (sign_body S q_s (cm,stateless)) h (response,h') != 0%R ->
  dfst (Pr_code (forge_body S true (cm,sig)) h') true = 0%R.
Proof.
move=> hs.
rewrite /forge_body bind_ret.
apply: ps_check_replay.
apply/negPn/negP => hout.
by move: hs; rewrite (ps_sign_log S q_s (cm,stateless) h response h' hout) eqxx.
Qed.
