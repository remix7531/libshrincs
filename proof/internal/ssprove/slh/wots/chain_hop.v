(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.wots.chain_hop

    The WOTS-TW chain-collision hop: the class is the type-0 hash class, the
    universe queries every chain step of every key of the virtual hypertree,
    and the witness of an accepted forgery is a collision at an honest chain
    step. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  model.merkle model.xmss bridge.table games wots.classes wots.schedule
  wots.universe hypertree.layer hypertree.forgery.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  th_form filter hop.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From mathcomp Require Import word_ssrZ word.

#[local] Open Scope nat_scope.

Local Opaque leaves_trace leaves_prog slh_wots_keys.

(** An address outside every hash class pins the public seed. *)
Definition slh_pin_tweak : tweak :=
  tweak_of (WotsTwPrf (uint U8 0) (uint U64 0) (uint U32 0) (uint U32 0)).

Definition chain_targets pp keys : seq tcr_call :=
  class_calls slh_wots_hash_class (leaves_trace pp keys).

Definition chain_wit (keys : shrincs_slh_secret_table) (pk : slh_public_key)
    (cm : slh_message) (sg : slh_signature) : option (nat * tcr_msg) :=
  match shrincs_slh_forgery_case keys pk cm sg with
  | Some (CaseColl ad x y) =>
      if slh_wots_hash_class (slh_th_tweak ad) then
        Some (index (hcall_trace ad y) (chain_targets pk.1 keys),
          slh_th_message ad x)
      else None
  | _ => None
  end.

Definition chain_hop : slh_tcr_hop := {|
  hop_cls := slh_wots_hash_class;
  hop_p := slh_wots_count * (slh_chain_count * slh_chain_base);
  hop_pin := slh_pin_tweak;
  hop_calls := leaves_trace;
  hop_univ := leaves_prog slh_wots_hash_class;
  hop_wit := chain_wit |}.

Lemma chain_hop_targets pp keys :
  hop_targets chain_hop pp keys = chain_targets pp keys.
Proof. by []. Qed.

Lemma chain_wit_ok keys (pk : slh_public_key) (cm : slh_message)
    (sg : slh_signature) j m :
  pk.2 = slh_model_root pk.1 keys ->
  slh_message_valid cm ->
  slh_dsa_verify cm.2 sg cm.1 pk.1 pk.2 ->
  chain_wit keys pk cm sg = Some (j, m) ->
  exists t m0,
    [/\ qnth (chain_targets pk.1 keys) j = Some (t, m0), m != m0 &
        Th pk.1 t m = Th pk.1 t m0].
Proof.
move=> hroot hvalid hver hw.
have hcase := @shrincs_slh_forgery_case_ok keys pk cm sg hroot hver.
rewrite /chain_wit in hw.
case hc: (shrincs_slh_forgery_case keys pk cm sg) => [[ad x y|ad x y]|] in hw hcase;
  try by [].
move: hw.
case hcl: (slh_wots_hash_class (slh_th_tweak ad)) => //.
move=> [hj hm].
case: hcase => hxy hsz hhash hhon.
case: hhon => [[l [t [k [i [jj [hco hi hjj had hy]]]]]] |
  [[l [t [k [hco had hy]]]] | [l [t [k [h [p [hco h0 h9 had hy]]]]]]]].
- clear hc.
  subst j m ad y.
  move/and3P: hco => [hl ht hk].
  move: hhash hxy hsz.
  case: x => [|u [|u2 xs]] // hhash hxy hsz.
  set ad := shrincs_slh_wots_hash_address (l, t, k) i jj.
  have hmem := chain_call_mem pk.1 keys l t k i jj hl ht hk hi hjj.
  set e := hcall_trace ad _ in hmem.
  have hix : index e (chain_targets pk.1 keys) < size (chain_targets pk.1 keys).
  { by rewrite index_mem. }
  have [v hv] := qnth_some _ _ hix.
  have hn := qnth_nth e _ _ v hv.
  rewrite nth_index // in hn.
  rewrite -hn in hv.
  exists e.1, e.2.
  split.
  + exact: hv.
  + apply: contra hxy => /eqP he.
    have hu : u = shrincs_slh_chain shrincs_slh_table pk.1 (l, t, k) i
      (wots_secret keys (l, t, k) i) 0 jj := val_inj he.
    by rewrite hu eqxx.
  + have e1 := shrincs_slh_sha256_hash_Th pk.1 ad [:: u] erefl.
    have e2 := shrincs_slh_sha256_hash_Th pk.1 ad
      [:: shrincs_slh_chain shrincs_slh_table pk.1 (l, t, k) i
        (wots_secret keys (l, t, k) i) 0 jj] erefl.
    exact: (etrans (esym e1) (etrans hhash e2)).
- by move: hcl; rewrite had.
- by move: hcl; rewrite had.
Qed.

Lemma chain_hop_ok : slh_tcr_hop_ok chain_hop.
Proof.
split.
- move=> L keys.
  exact: leaves_prog_valid.
- move=> keys.
  exact: kprog_leaves.
- by [].
- move=> pp keys.
  rewrite chain_hop_targets.
  exact: chain_targets_uniq.
- move=> pp keys.
  rewrite chain_hop_targets /chain_targets chain_targets_size.
  exact: leq_mul (leqnn _) (leq_mul (leqnn _) (leq_pred _)).
- move=> keys pk cm sg j m hroot hv hver hw.
  rewrite chain_hop_targets.
  exact: (@chain_wit_ok keys pk cm sg j m hroot hv hver hw).
Qed.
