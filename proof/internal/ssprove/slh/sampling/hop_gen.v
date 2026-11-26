(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.sampling.hop_gen

    Generation of the stateless hop: the reduction samples the keys, commits
    the class targets of the universe, reveals the public seed and stores the
    same state as the endpoint. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params bridge.model
  bridge.table games.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  filter rhl_eq hop.
From mathcomp Require Import word_ssrZ word reals.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

#[local] Arguments smtcr.SMTCR_game : simpl never.
Local Opaque smtcr.SMTCR_game.
Local Opaque slh_sample_keys slh_secret_schedule slh_model_root slh_model_sign
  slh_filtered_game R_slh_tcr.

Lemma code_link_getr {A : choiceType} (l : Location) (k : l -> raw_code A)
    (G : raw_package) :
  code_link (getr l k) G = getr l (fun x => code_link (k x) G).
Proof. reflexivity. Qed.

Lemma code_link_putr {A : choiceType} (l : Location) (v : l) (k : raw_code A)
    (G : raw_package) :
  code_link (putr l v k) G = putr l v (code_link k G).
Proof. reflexivity. Qed.

Lemma slh_hop_gen_sim (hop : slh_tcr_hop) (hok : slh_tcr_hop_ok hop)
    (hedged : bool) (q_s : nat) (K : slh_filter) (bit : bool) :
  ⊢ ⦃ λ '(h0,h1), slh_hop_inv hop (h0,h1) ⦄
    resolve (slh_filtered_game hedged q_s (slh_hybrid hop K bit))
      (slh_GEN, ('unit, slh_public_key)) tt
    ≈ code_link (resolve (R_slh_tcr hop hok hedged q_s K)
        (slh_GEN, ('unit, slh_public_key)) tt)
      (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit)
  ⦃ λ '(x,h0) '(y,h1), x = y /\ slh_hop_inv hop (h0,h1) ⦄.
Proof.
apply: (rhl_eq_l _ _ _ _ _ (slh_gen_resolve hedged q_s (slh_hybrid hop K bit))).
apply: (rhl_eq_r _ _ _ _ _ (f_equal (fun c => code_link c
  (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit))
  (slh_tcr_gen_resolve hop hok hedged q_s K))).
unfold slh_gen_body, slh_tcr_gen.
rewrite code_link_getr.
have hsync : ProvenBy (syncs slh_state_loc) (slh_hop_inv hop).
{ move=> [h0 h1] hi.
  apply: (slh_hop_inv_get hop slh_state_loc _ h0 h1 hi).
  by rewrite /slh_service_locs; fmap_solve. }
eapply (@r_get_vs_get_remember_rhs _ _ _ _ _ _ _ hsync).
move=> sto.
case: sto => [st|].
- apply: r_fail.
rewrite code_link_assertD.
apply: r_assertD_same => e.
rewrite code_link_getr.
have hd_sync : ProvenBy (syncs slh_done_loc)
    (slh_hop_inv hop ⋊ rem_rhs slh_state_loc None).
{ move=> [h0 h1] [hi _].
  apply: (slh_hop_inv_get hop slh_done_loc _ h0 h1 hi).
  by rewrite /slh_service_locs; fmap_solve. }
eapply (@r_get_vs_get_remember_rhs _ _ _ _ _ _ _ hd_sync).
move=> done.
case: done.
- apply: r_fail.
rewrite code_link_assertD.
apply: r_assertD_same => e'.
rewrite code_link_bind.
have heval : code_link (opr tcr_eval_op (hop_pin hop, [::]) (fun y => ret y))
    (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit) =
  resolve (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit)
    tcr_eval_op (hop_pin hop, [::]).
{ by rewrite /= bind_ret. }
rewrite heval (tcr_eval_lazy (hop_cls hop) (hop_p hop) bit (hop_pin hop) [::]
  (hop_pin_class hop hok)).
eapply (r_get_bind_rhs tcr_pp_loc None).
move=> h0 h1 [[hi hs] hd].
have [_ hr] := slh_hop_invE hop h0 h1 hi.
change (get_heap h1 slh_state_loc = None) in hs.
rewrite hs in hr.
by case: hr.
rewrite bind_assoc.
rewrite bind_assoc.
eapply (@r_scheme_bind (bytes 16) slh_public_key (dBytes 16));
  first exact: prog_valid.
move=> pp.
eapply rpre_weaken_rule with (pre := fun '(h0,h1) => slh_gen_pre None (h0,h1));
  last first.
- move=> h0 h1 [[hi hs] hd].
  have [he hr] := slh_hop_invE hop h0 h1 hi.
  change (get_heap h1 slh_state_loc = None) in hs.
  rewrite hs in hr.
  by case: hr.
eapply r_put_rhs_weak with (pre' := fun '(h0,h1) => slh_gen_pre (Some pp) (h0,h1));
  first exact: slh_gen_pre_seed.
rewrite code_link_bind.
have bret : forall (A B : choiceType) (x : A) (k : A -> raw_code B),
  bind (ret x) k = k x by [].
rewrite bret.
rewrite (code_link_scheme _ _ _ _
  (slh_sample_keys_valid emptym [interface] slh_secret_schedule)).
eapply (@r_scheme_bind shrincs_slh_secret_table slh_public_key
  (slh_sample_keys slh_secret_schedule)); first exact: slh_sample_keys_valid.
move=> keys.
exact: (slh_hop_generate_sim hop hok bit keys pp).
Qed.
