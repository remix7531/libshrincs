(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.hypertree.layer

    One XMSS layer of a forged hypertree signature. If the layer recovers the
    honest root, then either the forged component equals the honest one for
    the honest message of the key, or a collision at an honest hash call
    exposes the first inconsistent node. The case is computable, so a
    reduction can route it. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs.internal.ssprove.slh Require Import params model.address model.merkle
  model.wots model.xmss hypertree.merkle_extract wots.schedule.
From Stdlib Require Import Lia.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Definition slh_coord_ok (l t k : nat) : bool :=
  [&& l < slh_layer_count, t < slh_layer_trees l & k < 2 ^ slh_xmss_height].

Section Layer.
Context (P : slh_params) (pp : slh_PP P) (sk : slh_Key P).

Local Abbreviation N := (slh_N P).

(** A witness that two different inputs hash alike at one address ([CaseColl]),
    or that the forged input hashes to the honest image of a hidden input
    ([CasePre]). *)
Variant slh_case : Type :=
  | CaseColl (a : shrincs_slh_address) (x y : seq N)
  | CasePre (a : shrincs_slh_address) (x y : N).

Definition shrincs_slh_wots_ends (a : shrincs_slh_coord)
    (s : shrincs_slh_wots_signature P) : slh_chain_count.-tuple N :=
  [tuple shrincs_slh_chain P pp a i (tnth s i) 0 slh_chain_base.-1
    | i < slh_chain_count].

Definition shrincs_slh_wots_ends_of_sig (a : shrincs_slh_coord) (m : N)
    (s : shrincs_slh_wots_signature P) : slh_chain_count.-tuple N :=
  [tuple let d := tnth (slh_encode P m) i in
    shrincs_slh_chain P pp a i (tnth s i) d (slh_chain_base.-1 - d)
    | i < slh_chain_count].

Lemma shrincs_slh_wots_public_ends a s :
  shrincs_slh_wots_public P pp a s =
  slh_hash P pp (shrincs_slh_wots_pk_address a) (shrincs_slh_wots_ends a s).
Proof. by []. Qed.

Lemma shrincs_slh_wots_recover_ends a m s :
  shrincs_slh_wots_recover P pp a m s =
  slh_hash P pp (shrincs_slh_wots_pk_address a) (shrincs_slh_wots_ends_of_sig a m s).
Proof. by []. Qed.

(** Chain classification at the first chain whose forged digit is below the
    honest one. *)
Definition shrincs_slh_chain_case (a : shrincs_slh_coord) (M m : N)
    (s : shrincs_slh_wots_signature P) : option slh_case :=
  match ohead [seq i <- enum 'I_slh_chain_count |
      nat_of_ord (tnth (slh_encode P m) i) < nat_of_ord (tnth (slh_encode P M) i)] with
  | Some i =>
      let d := nat_of_ord (tnth (slh_encode P M) i) in
      let d' := nat_of_ord (tnth (slh_encode P m) i) in
      let x := tnth s i in
      let secret := slh_prf P pp sk (shrincs_slh_wots_prf_address a i) in
      let honest := shrincs_slh_chain P pp a i secret 0 d in
      match chain_extractc (slh_PP P) (slh_N P) slh_chain_base
          (fun pp i j x => slh_hash P pp (shrincs_slh_wots_hash_address a i j) [:: x])
          pp i x d' honest d slh_chain_base.-1 with
      | ChainColl k u v =>
          Some (CaseColl (shrincs_slh_wots_hash_address a i k) [:: u] [:: v])
      | ChainMeet =>
          Some (CasePre (shrincs_slh_wots_hash_address a i d.-1)
            (shrincs_slh_chain P pp a i x d' (d.-1 - d'))
            (shrincs_slh_chain P pp a i secret 0 d.-1))
      end
  | None => None
  end.

(* ------------------------------------------------------------------ *)
(** ** Honest hash calls and case specification *)

Definition shrincs_slh_honest_secret (a : shrincs_slh_coord) i :=
  slh_prf P pp sk (shrincs_slh_wots_prf_address a i).

Definition slh_honest_call (ad : shrincs_slh_address) (y : seq N) : Prop :=
  (exists l t k i j, [/\ slh_coord_ok l t k, i < slh_chain_count,
      j < slh_chain_base.-1,
      ad = shrincs_slh_wots_hash_address (l, t, k) i j &
      y = [:: shrincs_slh_chain P pp (l, t, k) i
        (shrincs_slh_honest_secret (l, t, k) i) 0 j]]) \/
  (exists l t k, [/\ slh_coord_ok l t k,
      ad = shrincs_slh_wots_pk_address (l, t, k) &
      y = shrincs_slh_wots_ends (l, t, k)
        (shrincs_slh_wots_secrets P pp sk (l, t, k))]) \/
  (exists l t k h p, [/\ slh_coord_ok l t k, 0 < h, h <= slh_xmss_height,
      ad = shrincs_slh_xmss_address (l, t, k) h p &
      y = [:: shrincs_slh_xmss_node P pp sk (l, t, k) h.-1 p.*2;
              shrincs_slh_xmss_node P pp sk (l, t, k) h.-1 p.*2.+1]]).

Definition slh_case_ok (c : slh_case) : Prop :=
  match c with
  | CaseColl ad x y =>
      [/\ x != y, size x = size y, slh_hash P pp ad x = slh_hash P pp ad y
        & slh_honest_call ad y]
  | CasePre ad x y =>
      [/\ slh_hash P pp ad [:: x] = slh_hash P pp ad [:: y]
        & slh_honest_call ad [:: y]]
  end.

Section ChainSpec.
Context (antichain : forall m M : N, m != M ->
  exists i : 'I_slh_chain_count,
    nat_of_ord (tnth (slh_encode P m) i) < nat_of_ord (tnth (slh_encode P M) i)).

Lemma shrincs_slh_chain_case_ok l t k (M m : N) s :
  slh_coord_ok l t k -> m != M ->
  shrincs_slh_wots_ends_of_sig (l, t, k) m s =
    shrincs_slh_wots_ends (l, t, k) (shrincs_slh_wots_secrets P pp sk (l, t, k)) ->
  match shrincs_slh_chain_case (l, t, k) M m s with
  | Some c => slh_case_ok c
  | None => False
  end.
Proof.
move=> hco hne hends.
rewrite /shrincs_slh_chain_case.
have [i hlt] := antichain hne.
set pr := (fun i : 'I_slh_chain_count =>
  nat_of_ord (tnth (slh_encode P m) i) < nat_of_ord (tnth (slh_encode P M) i)).
have [i0 E] : exists i0, ohead [seq i <- enum 'I_slh_chain_count | pr i] = Some i0.
{ case Ef: [seq i <- enum 'I_slh_chain_count | pr i] => [|x s'].
  - have hin : i \in [seq i <- enum 'I_slh_chain_count | pr i]
      by rewrite mem_filter /pr hlt mem_enum.
    by move: hin; rewrite Ef.
  - by exists x. }
rewrite E.
have hm := ohead_mem E.
move: hm; rewrite mem_filter => /andP [hlt0 _].
set d := nat_of_ord (tnth (slh_encode P M) i0).
set d' := nat_of_ord (tnth (slh_encode P m) i0).
have hd : d < slh_chain_base := ltn_ord _.
have hheq := congr1 (fun t => tnth t i0) hends.
rewrite /shrincs_slh_wots_ends_of_sig /shrincs_slh_wots_ends !tnth_mktuple in hheq.
set F' := (fun (pp : slh_PP P) (i j : nat) (x : N) =>
  slh_hash P pp (shrincs_slh_wots_hash_address (l, t, k) i j) [:: x]).
set secret := slh_prf P pp sk (shrincs_slh_wots_prf_address (l, t, k) i0).
set x := tnth s i0.
have hd15 : d <= slh_chain_base.-1 by rewrite -ltnS (ltn_predK hd).
have hch : chainc (slh_PP P) (slh_N P) slh_chain_base F' pp i0 x d'
    (slh_chain_base.-1 - d') =
  chainc (slh_PP P) (slh_N P) slh_chain_base F' pp i0
    (shrincs_slh_chain P pp (l, t, k) i0 secret 0 d) d (slh_chain_base.-1 - d).
{ have hs := chainc_split (slh_PP P) (slh_N P) slh_chain_base F' pp i0 secret 0 d
    slh_chain_base.-1 (leq0n _) hd15.
  rewrite !subn0 in hs.
  exact: (etrans hheq hs). }
have hfc := forgery_cases (slh_PP P) (slh_N P) slh_chain_base F' pp i0 d _ d' x hlt0 hd hch.
cbv iota beta zeta.
case hx: (chain_extractc (slh_PP P) (slh_N P) slh_chain_base F' pp i0 x d'
  (shrincs_slh_chain P pp (l, t, k) i0 secret 0 d) d slh_chain_base.-1)
  => [k' u v|].
- rewrite hx in hfc.
  case: hfc => /andP [hdk hk15] hv hne' hfeq.
  have hk16 : k' < slh_chain_base by exact: ltn_trans hk15 (ltnSn _).
  rewrite !FcE // in hfeq.
  have hk : (d + (k' - d))%nat = k' := subnKC hdk.
  have hcat := chainc_cat (slh_PP P) (slh_N P) slh_chain_base F' pp i0 secret 0 d
    (k' - d).
  rewrite hk add0n in hcat.
  split.
  + by apply: (contra _ hne') => /eqP [->]; exact: eqxx.
  + by [].
  + exact: hfeq.
  + left; exists l, t, k, i0, k'.
    split; [exact: hco | exact: ltn_ord | exact: hk15 | reflexivity | by rewrite hv -hcat].
- rewrite hx in hfc.
  have hdpos : 0 < d := leq_ltn_trans (leq0n d') hlt0.
  have hpre := forgery_pre_preimage (slh_PP P) (slh_N P) slh_chain_base F' pp i0 d _ _
    d' hlt0 hfc.
  have hd1 : d.-1 < slh_chain_base.-1 by rewrite prednK // -ltnS (ltn_predK hd) ltnS.
  have hrc := chainc_rcons (slh_PP P) (slh_N P) slh_chain_base F' pp i0 secret 0 d.-1.
  rewrite add0n prednK // in hrc.
  split.
  + rewrite !FcE in hpre hrc; try by exact: ltn_trans hd1 (ltnSn _).
    exact: (etrans hpre hrc).
  + left; exists l, t, k, i0, d.-1.
    by split; [exact: hco | exact: ltn_ord | exact: hd1 | reflexivity | reflexivity].
Qed.

End ChainSpec.

(* ------------------------------------------------------------------ *)
(** ** Merkle classification *)

Definition shrincs_slh_merkle_case (l t k : nat) (wl : N) (auth : seq N) :
    option slh_case :=
  let a := (l, t, k) in
  let hash := shrincs_slh_xmss_hash P pp a in
  let node := shrincs_slh_xmss_node P pp sk a in
  let path := shrincs_slh_path_value hash k auth wl in
  match ohead [seq j <- iota 0 slh_xmss_height |
      andb (path j.+1 == node j.+1 (k %/ 2 ^ j.+1))
        (orb (path j != node j (k %/ 2 ^ j))
          (nth wl auth j != node j (shrincs_slh_sibling (k %/ 2 ^ j))))] with
  | Some j =>
      let p := k %/ 2 ^ j.+1 in
      let forged := if odd (k %/ 2 ^ j) then [:: nth wl auth j; path j]
        else [:: path j; nth wl auth j] in
      Some (CaseColl (shrincs_slh_xmss_address a j.+1 p) forged
        [:: node j p.*2; node j p.*2.+1])
  | None => None
  end.

Lemma shrincs_slh_merkle_case_ok l t k wl (auth : seq N) :
  slh_coord_ok l t k ->
  shrincs_slh_path_value (shrincs_slh_xmss_hash P pp (l, t, k)) k auth wl
    slh_xmss_height =
    shrincs_slh_xmss_node P pp sk (l, t, k) slh_xmss_height
      (k %/ 2 ^ slh_xmss_height) ->
  wl != shrincs_slh_xmss_leaf P pp sk (l, t, k) k ->
  match shrincs_slh_merkle_case l t k wl auth with
  | Some c => slh_case_ok c
  | None => False
  end.
Proof.
move=> hco hroot hne.
rewrite /shrincs_slh_merkle_case.
set hash := shrincs_slh_xmss_hash P pp (l, t, k).
set node := shrincs_slh_xmss_node P pp sk (l, t, k).
set path := shrincs_slh_path_value hash k auth wl.
set pr := (fun j : nat => andb (path j.+1 == node j.+1 (k %/ 2 ^ j.+1))
  (orb (path j != node j (k %/ 2 ^ j))
    (nth wl auth j != node j (shrincs_slh_sibling (k %/ 2 ^ j))))).
have [j hj hbad] := shrincs_slh_path_first_bad hroot hne.
have [j0 E] : exists j0, ohead [seq j <- iota 0 slh_xmss_height | pr j] = Some j0.
{ case Ef: [seq j <- iota 0 slh_xmss_height | pr j] => [|x s'].
  - have hin : j \in [seq j <- iota 0 slh_xmss_height | pr j].
    { rewrite mem_filter; apply/andP; split; last by rewrite mem_iota add0n leq0n hj.
      rewrite /pr; apply/andP; split; [exact/eqP/hbad.1 | exact: hbad.2]. }
    by move: hin; rewrite Ef.
  - by exists x. }
rewrite E.
have hm := ohead_mem E.
move: hm; rewrite mem_filter => /andP [hp0 hin0].
move: hin0; rewrite mem_iota add0n => /andP [_ hj0].
move/andP: hp0 => [/eqP hnext hdiff].
set q := k %/ 2 ^ j0.
have hq : k %/ 2 ^ j0.+1 = q./2 by rewrite expnSr divnMA divn2.
set p := k %/ 2 ^ j0.+1.
have hstep : path j0.+1 = (if odd q then hash j0.+1 p (nth wl auth j0) (path j0)
    else hash j0.+1 p (path j0) (nth wl auth j0)).
{ by rewrite /path shrincs_slh_path_valueS /shrincs_slh_merkle_step. }
have hnode : node j0.+1 p = hash j0.+1 p (node j0 p.*2) (node j0 p.*2.+1) := erefl.
have hodd := odd_double_half q.
rewrite -hq in hodd.
have hsib : shrincs_slh_sibling q = (if odd q then q.-1 else q.+1) by [].
have hcall : slh_honest_call (shrincs_slh_xmss_address (l, t, k) j0.+1 p)
    [:: node j0 p.*2; node j0 p.*2.+1].
{ right; right; exists l, t, k, j0.+1, p.
  by split; [exact: hco | exact: ltn0Sn | exact: hj0 | reflexivity | reflexivity]. }
cbv iota beta zeta.
rewrite /slh_case_ok.
case ho: (odd q) in hodd hstep hsib hdiff |- *.
- have hq1 : q = p.*2.+1 := esym hodd.
  rewrite hq1 /= in hsib.
  rewrite -/q hq1 hsib in hdiff.
  split; [| by [] | exact: (etrans (esym hstep) (etrans hnext hnode)) | exact: hcall].
  apply/negP => /eqP [h1 h2].
  move/orP: hdiff => [] /negP; apply.
  + by rewrite h2.
  + by rewrite h1.
- have hq1 : q = p.*2 := esym hodd.
  rewrite hq1 /= in hsib.
  rewrite -/q hq1 hsib in hdiff.
  split; [| by [] | exact: (etrans (esym hstep) (etrans hnext hnode)) | exact: hcall].
  apply/negP => /eqP [h1 h2].
  move/orP: hdiff => [] /negP; apply.
  + by rewrite h1.
  + by rewrite h2.
Qed.

(* ------------------------------------------------------------------ *)
(** ** One layer *)

Definition shrincs_slh_layer_case (l t k : nat) (M m : N)
    (c : shrincs_slh_xmss_signature P) : option slh_case :=
  let a := (l, t, k) in
  let wl := shrincs_slh_wots_recover P pp a m c.1 in
  if wl != shrincs_slh_xmss_leaf P pp sk a k then
    shrincs_slh_merkle_case l t k wl c.2
  else if shrincs_slh_wots_ends_of_sig a m c.1 !=
      shrincs_slh_wots_ends a (shrincs_slh_wots_secrets P pp sk a) then
    Some (CaseColl (shrincs_slh_wots_pk_address a)
      (shrincs_slh_wots_ends_of_sig a m c.1)
      (shrincs_slh_wots_ends a (shrincs_slh_wots_secrets P pp sk a)))
  else if m != M then shrincs_slh_chain_case a M m c.1
  else None.

Section LayerSpec.
Context (antichain : forall m M : N, m != M ->
  exists i : 'I_slh_chain_count,
    nat_of_ord (tnth (slh_encode P m) i) < nat_of_ord (tnth (slh_encode P M) i)).

Lemma shrincs_slh_layer_case_ok l t k (M m : N) c :
  slh_coord_ok l t k ->
  shrincs_slh_xmss_recover P pp (l, t, k) m c =
    shrincs_slh_xmss_node P pp sk (l, t, k) slh_xmss_height
      (k %/ 2 ^ slh_xmss_height) ->
  match shrincs_slh_layer_case l t k M m c with
  | Some cs => slh_case_ok cs
  | None => m = M
  end.
Proof.
move=> hco hroot.
rewrite /shrincs_slh_layer_case.
case hwl: (shrincs_slh_wots_recover P pp (l, t, k) m c.1 !=
    shrincs_slh_xmss_leaf P pp sk (l, t, k) k).
- have hroot' : shrincs_slh_path_value (shrincs_slh_xmss_hash P pp (l, t, k)) k
      (tval c.2) (shrincs_slh_wots_recover P pp (l, t, k) m c.1) slh_xmss_height =
    shrincs_slh_xmss_node P pp sk (l, t, k) slh_xmss_height
      (k %/ 2 ^ slh_xmss_height) := hroot.
  have hm := shrincs_slh_merkle_case_ok hco hroot' hwl.
  move: hm; case: (shrincs_slh_merkle_case l t k
    (shrincs_slh_wots_recover P pp (l, t, k) m c.1) (tval c.2)) => [cs|] //.
- move/negbFE/eqP: hwl => hwl.
  case hends: (shrincs_slh_wots_ends_of_sig (l, t, k) m c.1 !=
      shrincs_slh_wots_ends (l, t, k) (shrincs_slh_wots_secrets P pp sk (l, t, k))).
  + split.
    * by apply/negP => /eqP /val_inj he; move/negP: hends; apply; rewrite he eqxx.
    * by rewrite !size_tuple.
    * rewrite -shrincs_slh_wots_recover_ends hwl.
      reflexivity.
    * right; left; exists l, t, k; split => //.
  + move/negbFE/eqP: hends => hends.
    case hmM: (m != M).
    * have hc := shrincs_slh_chain_case_ok antichain hco hmM hends.
      move: hc; case: (shrincs_slh_chain_case (l, t, k) M m c.1) => [cs|] //.
    * by move/negbFE/eqP: hmM.
Qed.

End LayerSpec.

End Layer.
