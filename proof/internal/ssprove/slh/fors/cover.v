(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.cover

    The ITSR reduction of the ideal-key stateless endpoint. The cover game is
    the endpoint with the ITSR bookkeeping inlined at every fresh randomizer
    input. Its terminal bit is a function of the acceptance of the forgery
    and of its ITSR win. The reduction queries the ITSR game at the same
    inputs, so it agrees with the cover game step by step. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability
  toolkit.relational_rules.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import params games bridge.table
  fors.coverage.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_itsr_log_loc := itsr.itsr_log_loc shrincs_itsr_khf.
Definition slh_itsr_locations : Locations :=
  [fmap slh_itsr_log_loc; itsr.itsr_count_loc; itsr.itsr_done_loc].

Definition slh_itsr_query_sig :=
  mkopsig itsr.IQUERY (kh_M shrincs_itsr_khf) (kh_K shrincs_itsr_khf).
Definition slh_itsr_check_sig :=
  mkopsig itsr.ICHECK (kh_K shrincs_itsr_khf × kh_M shrincs_itsr_khf) 'bool.

(** A signing attempt with a given sampler of fresh randomizers. The
    ideal endpoint samples uniformly. *)
Definition slh_sign_with
    (fresh : slh_public_key -> slh_message -> raw_code (bytes 16))
    (hedged : bool) (q_s : nat) (cm : slh_message) :
    raw_code ('option slh_signature) :=
  st ← getSome slh_state_loc ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  count ← get slh_count_loc ;;
  #assert (count < q_s) ;;
  #put slh_count_loc := count.+1 ;;
  log ← get slh_log_loc ;;
  #put slh_log_loc := cm :: log ;;
  if slh_message_valid cm then
    random ← (if hedged then (dBytes 16 : raw_code (bytes 16))
      else ret st.2.1) ;;
    table ← get slh_randomizers_loc ;;
    R ← (if getm table (false, random ++ slh_frame cm) is Some R then ret R
      else
        R ← fresh st.2 cm ;;
        #put slh_randomizers_loc :=
          setm table (false, random ++ slh_frame cm) R ;;
        ret R) ;;
    ret (Some (slh_model_sign st.1 st.2 cm R))
  else ret None.

Definition slh_ideal_fresh (pk : slh_public_key) (cm : slh_message) :
    raw_code (bytes 16) := dBytes 16.

Lemma slh_sign_body_with hedged q_s cm :
  slh_sign_body hedged q_s cm = slh_sign_with slh_ideal_fresh hedged q_s cm.
Proof. by []. Qed.

(** The ITSR bookkeeping of a fresh randomizer, as the ITSR game does it. *)
Definition slh_cover_fresh (q_s : nat) (pk : slh_public_key)
    (cm : slh_message) : raw_code (bytes 16) :=
  done ← get itsr.itsr_done_loc ;;
  #assert ~~ done ;;
  count ← get itsr.itsr_count_loc ;;
  #assert (count < q_s)%nat ;;
  #put itsr.itsr_count_loc := count.+1 ;;
  R ← dBytes 16 ;;
  log ← get slh_itsr_log_loc ;;
  #put slh_itsr_log_loc := rcons log (R, slh_itsr_message pk cm) ;;
  ret R.

(** The reduction queries the ITSR game at the same input. *)
Definition slh_reduction_fresh (pk : slh_public_key) (cm : slh_message) :
    raw_code (bytes 16) :=
  opr slh_itsr_query_sig (slh_itsr_message pk cm) (fun R => ret R).

Definition slh_accepted (st : slh_public_key) (log : seq slh_message)
    (candidate : slh_message * slh_signature) : bool :=
  slh_message_valid candidate.1 && (candidate.1 \notin log) &&
  slh_dsa_verify candidate.1.2 candidate.2 candidate.1.1 st.1 st.2.

Definition slh_itsr_input (st : slh_public_key)
    (candidate : slh_message * slh_signature) :
    kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf :=
  (slice candidate.2 0 16, slh_itsr_message st candidate.1).

(** The acceptance of a forgery: from the state, the signing log and the
    candidate. *)
Definition slh_acc_fn : Type :=
  (shrincs_slh_secret_table * slh_public_key)%type -> seq slh_message ->
  (slh_message * slh_signature) -> bool.

Section Accept.
Context (acc : slh_acc_fn).

(** The terminal check of the cover game, with the ITSR bookkeeping inlined. *)
Definition slh_cover_check_body (f : bool -> bool -> bool)
    (candidate : slh_message * slh_signature) : raw_code 'bool :=
  st ← getSome slh_state_loc ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  log ← get slh_log_loc ;;
  #put slh_done_loc := true ;;
  idone ← get itsr.itsr_done_loc ;;
  #assert ~~ idone ;;
  #put itsr.itsr_done_loc := true ;;
  ilog ← get slh_itsr_log_loc ;;
  ret (f (acc st log candidate)
    (itsr.itsr_win shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_g ilog
      (slh_itsr_input st.2 candidate))).

(** The terminal check of the reduction. *)
Definition slh_reduction_check_body
    (candidate : slh_message * slh_signature) : raw_code 'bool :=
  st ← getSome slh_state_loc ;;
  done ← get slh_done_loc ;;
  #assert ~~ done ;;
  log ← get slh_log_loc ;;
  #put slh_done_loc := true ;;
  win ← opr slh_itsr_check_sig (slh_itsr_input st.2 candidate)
    (fun w => ret w) ;;
  ret (acc st log candidate && win).

Definition slh_cover_locations : Locations :=
  unionm slh_locations slh_itsr_locations.

Definition slh_cover_game (hedged : bool) (q_s : nat)
    (f : bool -> bool -> bool) : game slh_interface.
Proof.
notypeclasses refine [package slh_cover_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_gen_body };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_sign_with (slh_cover_fresh q_s) hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_cover_check_body f c }
].
ssprove_valid.
all: unfold slh_gen_body, slh_sign_with, slh_cover_fresh,
  slh_cover_check_body.
all: ssprove_valid.
exact: slh_sample_keys_valid.
Defined.

(** The ITSR reduction of the stateless endpoint. *)
Definition slh_itsr_reduction (hedged : bool) (q_s : nat) :
    package (itsr.I_ITSR shrincs_itsr_khf) slh_interface.
Proof.
notypeclasses refine [package slh_locations;
  [ slh_GEN ] : { 'unit ~> slh_public_key } (_) { slh_gen_body };
  [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
    slh_sign_with slh_reduction_fresh hedged q_s cm };
  [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
    slh_reduction_check_body c }
].
ssprove_valid.
all: unfold slh_gen_body, slh_sign_with, slh_reduction_fresh,
  slh_reduction_check_body.
all: ssprove_valid.
exact: slh_sample_keys_valid.
Defined.

(** The reduction and the ITSR game keep their state in disjoint locations. *)
Lemma slh_itsr_reduction_disj hedged q_s (b : bool) :
  disj (slh_itsr_reduction hedged q_s : nom_package)
    (shrincs_itsr_game q_s b : nom_package).
Proof.
unfold disj.
change (supp slh_locations `#` supp slh_itsr_locations).
apply/fdisjointP => x.
rewrite /supp /=.
move/imfsetP => [k hk ->].
apply/negP => /imfsetP [k' hk' he].
have hk2 : k = k' by rewrite -(Nominal.atomizeK k) he Nominal.atomizeK.
subst k'.
move: hk hk'.
rewrite /slh_locations /slh_itsr_locations /= !domm_set !domm0 !in_fset1U
  !in_fset0 /= !orbF => h1 h2.
case/orP: h1 => [/eqP e|h1]; first by (subst; move: h2 => /=).
case/orP: h1 => [/eqP e|h1]; first by (subst; move: h2 => /=).
case/orP: h1 => [/eqP e|h1]; first by (subst; move: h2 => /=).
case/orP: h1 => [/eqP e|/eqP e]; by (subst; move: h2 => /=).
Qed.

Lemma code_link_dBytes n (p : raw_package) :
  code_link (dBytes n : raw_code (bytes n)) p = dBytes n.
Proof. exact: (code_link_scheme emptym _ _ _ (prog_valid (dBytes n))). Qed.

(** Pushing [code_link] through the structure of the signing code. *)
Ltac lk := repeat first
  [ rewrite code_link_bind | rewrite code_link_assertD | rewrite code_link_if
  | rewrite code_link_dBytes | rewrite code_link_assert
  | progress cbn [code_link]
  | (congr (bind _ _); apply boolp.funext => ?)
  | (congr (assertD _ _); apply boolp.funext => ?)
  | (congr (putr _ _ _))
  | (congr (getr _ _); apply boolp.funext => ?) ].

(** The reduction's fresh randomizer is the cover game's, once the ITSR
    query is resolved. *)
Lemma slh_reduction_fresh_link q_s (b : bool) pk cm :
  code_link (slh_reduction_fresh pk cm) (shrincs_itsr_game q_s b) =
  slh_cover_fresh q_s pk cm.
Proof.
rewrite /slh_reduction_fresh /slh_cover_fresh.
cbn [code_link].
have hq : resolve (shrincs_itsr_game q_s b) slh_itsr_query_sig
    (slh_itsr_message pk cm) =
  (done ← get itsr.itsr_done_loc ;;
   #assert ~~ done ;;
   count ← get itsr.itsr_count_loc ;;
   #assert (count < q_s)%nat ;;
   #put itsr.itsr_count_loc := count.+1 ;;
   k ← dBytes 16 ;;
   log ← get slh_itsr_log_loc ;;
   #put slh_itsr_log_loc := rcons log (k, slh_itsr_message pk cm) ;;
   ret k)
  by rewrite /shrincs_itsr_game /resolve /= coerce_kleisliE.
rewrite hq bind_ret.
by [].
Qed.

#[local] Hint Resolve slh_itsr_reduction_disj : disj_db.

(** The reduction against the ITSR game is the cover game. *)
Lemma slh_itsr_reduction_perfect hedged q_s (b : bool) :
  perfect slh_interface
    (slh_cover_game hedged q_s (fun a w => a && (b && w)))
    (slh_itsr_reduction hedged q_s ∘ shrincs_itsr_game q_s b)%sep.
Proof.
ssprove_share_once.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (fun '(s0, s1) => s0 = s1)).
- exact: Invariant_eq.
intros id So To m has.
fmap_invert has.
- (* GEN: the same code on both sides *)
  have hl : resolve (slh_cover_game hedged q_s (fun a w => a && (b && w)))
      (mkopsig slh_GEN 'unit slh_public_key) m = slh_gen_body
    by rewrite /slh_cover_game /resolve /= coerce_kleisliE.
  rewrite hl resolve_link.
  have hr : resolve (slh_itsr_reduction hedged q_s)
      (mkopsig slh_GEN 'unit slh_public_key) m = slh_gen_body
    by rewrite /slh_itsr_reduction /resolve /= coerce_kleisliE.
  rewrite hr.
  have hv : ValidCode slh_locations emptym slh_gen_body.
  { rewrite /slh_gen_body.
    ssprove_valid.
    exact: slh_sample_keys_valid. }
  rewrite (code_link_scheme slh_locations _ _ _ hv).
  eapply rpost_weaken_rule; first exact: rreflexivity_rule.
  by move=> [a s] [b2 t] [-> ->].
- (* SIGN: the fresh randomizer of the reduction is the cover bookkeeping *)
  have hl : resolve (slh_cover_game hedged q_s (fun a w => a && (b && w)))
      (mkopsig slh_SIGN slh_message ('option slh_signature)) m =
    slh_sign_with (slh_cover_fresh q_s) hedged q_s m
    by rewrite /slh_cover_game /resolve /= coerce_kleisliE.
  have hr : resolve (slh_itsr_reduction hedged q_s)
      (mkopsig slh_SIGN slh_message ('option slh_signature)) m =
    slh_sign_with slh_reduction_fresh hedged q_s m
    by rewrite /slh_itsr_reduction /resolve /= coerce_kleisliE.
  rewrite hl resolve_link hr.
  rewrite /slh_sign_with.
  cbn [code_link bind].
  ssprove_sync_eq.
  move=> st.
  rewrite code_link_assertD.
  ssprove_sync_eq.
  move=> hs.
  cbn [bind code_link].
  ssprove_sync_eq.
  move=> done.
  rewrite code_link_assertD.
  ssprove_sync_eq.
  move=> hd.
  cbn [bind code_link].
  ssprove_sync_eq.
  move=> count.
  rewrite code_link_assertD.
  ssprove_sync_eq.
  move=> hc.
  cbn [bind code_link].
  ssprove_sync_eq.
  ssprove_sync_eq.
  move=> log.
  cbn [bind code_link].
  ssprove_sync_eq.
  cbn [bind code_link].
  case hv: (slh_message_valid m); last first.
  { cbn [code_link].
    eapply rpost_weaken_rule; first exact: rreflexivity_rule.
    by move=> [a s] [b2 t] [-> ->]. }
  clear hl hr.
  rewrite code_link_bind.
  case: hedged.
  + (* hedged: the signing randomness is sampled *)
    rewrite code_link_dBytes.
    eapply r_scheme_bind; [exact _|].
    move=> random.
    cbn [code_link bind].
    ssprove_sync_eq.
    move=> table.
    case htab: (getm table (false, random ++ slh_frame m)) => [R|].
    * cbn [code_link bind].
      eapply rpost_weaken_rule; first exact: rreflexivity_rule.
      by move=> [a s] [b2 t] [-> ->].
    * rewrite code_link_bind code_link_bind slh_reduction_fresh_link.
      cbn [code_link].
      eapply rpost_weaken_rule; first exact: rreflexivity_rule.
      by move=> [a s] [b2 t] [-> ->].
  + (* deterministic: the public seed stands in for the randomness *)
    cbn [code_link bind].
    ssprove_sync_eq.
    move=> table.
    case htab: (getm table (false, (getSome st hs).2.1 ++ slh_frame m))
      => [R|].
    * cbn [code_link bind].
      eapply rpost_weaken_rule; first exact: rreflexivity_rule.
      by move=> [a s] [b2 t] [-> ->].
    * rewrite code_link_bind code_link_bind slh_reduction_fresh_link.
      cbn [code_link].
      eapply rpost_weaken_rule; first exact: rreflexivity_rule.
      by move=> [a s] [b2 t] [-> ->].
- (* CHECK: the ITSR check is resolved to the inlined bookkeeping *)
  have hl : resolve (slh_cover_game hedged q_s (fun a w => a && (b && w)))
      (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) m =
    slh_cover_check_body (fun a w => a && (b && w)) m
    by rewrite /slh_cover_game /resolve /= coerce_kleisliE.
  have hr : resolve (slh_itsr_reduction hedged q_s)
      (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) m =
    slh_reduction_check_body m
    by rewrite /slh_itsr_reduction /resolve /= coerce_kleisliE.
  rewrite hl resolve_link hr.
  rewrite /slh_cover_check_body /slh_reduction_check_body.
  cbn [code_link bind].
  ssprove_sync_eq.
  move=> st.
  rewrite code_link_assertD.
  ssprove_sync_eq.
  move=> hs.
  cbn [bind code_link].
  ssprove_sync_eq.
  move=> done.
  rewrite code_link_assertD.
  ssprove_sync_eq.
  move=> hd.
  cbn [bind code_link].
  ssprove_sync_eq.
  move=> log.
  cbn [bind code_link].
  ssprove_sync_eq.
  cbn [bind code_link].
  have hq : resolve (shrincs_itsr_game q_s b) slh_itsr_check_sig
      (slh_itsr_input (getSome st hs).2 m) =
    (done ← get itsr.itsr_done_loc ;;
     #assert ~~ done ;;
     #put itsr.itsr_done_loc := true ;;
     log ← get slh_itsr_log_loc ;;
     ret (b && itsr.itsr_win shrincs_itsr_khf shrincs_itsr_entry
       shrincs_itsr_g log (slh_itsr_input (getSome st hs).2 m)))
    by rewrite /shrincs_itsr_game /resolve /= coerce_kleisliE.
  rewrite hq.
  cbn [bind].
  ssprove_sync_eq.
  move=> idone.
  eapply r_transR; first exact: r_bind_assertD_sym.
  ssprove_sync_eq.
  move=> hid.
  cbn [bind].
  ssprove_sync_eq.
  ssprove_sync_eq.
  move=> ilog.
  apply r_ret.
  by move=> s0 s1 h.
Qed.

End Accept.
