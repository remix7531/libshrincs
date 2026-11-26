(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.pwit

    The witnesses of the WOTS branch in the world [P]: the instance of the
    forgery, its first chain below the honest digit, and the preimage and
    collision witnesses read from the classification of that chain. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  model.xmss model.fors model.hypertree model.signature bridge.digest
  bridge.digits bridge.verify hypertree.layer hypertree.forgery bridge.table
  bridge.model games wots.classes wots.schedule wots.universe sampling.th_form
  sampling.filter sampling.tcr_service sampling.kprog ud.model ud.games ud.final
  ud.pre ud.puniverse ud.wf ud.pexit ud.pfresh.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Local Opaque shrincs_slh_chain shrincs_slh_sha256_hash slh_ud_schedule
  ud_chains ud_root ud_lookup shrincs_slh_fors_recover shrincs_slh_decode_fors
  shrincs_slh_decode_hypertree shrincs_slh_sha256_fors_indices
  shrincs_slh_fors_public slh_dsa_digest_message slice.

(** The first chain whose forged digit is below the honest one. *)
Definition pdrop (m' M : bytes 16) : option nat :=
  ohead [seq i <- iota 0 slh_chain_count | ud_digit m' i < ud_digit M i].

(** The chain case of the forgery: the classification of the first chain
    below the honest digit, with the data to read the witness. *)
Definition pcase (keys : shrincs_slh_secret_table) (pk : slh_public_key)
    (cm : slh_message) (sg : slh_signature) :
    option (ccase (slh_N shrincs_slh_table) * shrincs_slh_coord * nat * nat *
      nat * bytes 16) :=
  match slh_forgery_path pk cm sg with
  | None => None
  | Some (idx, node, hs) =>
      let view := slh_ud_view ud_fpos keys pk.1 in
      match slh_wf_inst view pk.1 0 idx node hs with
      | None => None
      | Some (a, m', s) =>
          let M := (view a).1.2 in
          match pdrop m' M with
          | None => None
          | Some i =>
              let d := ud_digit M i in
              let d' := ud_digit m' i in
              let x := nth (zeros 16) (tval s) i in
              let yv := odflt (zeros 16) (getm keys (ud_address a i d)) in
              Some (pext pk.1 a i x yv d' d, a, i, d, d', x)
          end
      end
  end.

Definition ptl (pp : bytes 16) (keys : shrincs_slh_secret_table) : seq tweak :=
  flatten [seq ptweaks k (ud_digit (ud_msg ud_fpos (ud_lookup keys) keys pp
    k.1.1 (addn (muln k.1.2 (expn 2 slh_xmss_height)) k.2)))
    | k <- pvis slh_layer_count 0].

(** The preimage extractor. *)
Definition pcand : slh_pre_cand :=
  fun keys pk cm sg =>
    match pcase keys pk cm sg with
    | Some (ChainMeet, a, i, d, d', x) =>
        Some (ud_fidx (a, i) d.-1,
          tval (shrincs_slh_chain shrincs_slh_table pk.1 a i x d' (d.-1 - d')))
    | _ => None
    end.

(** The collision witness: the index of the target tweak in the list of
    the targets and the forged chain input. *)
Definition pwit : shrincs_slh_secret_table -> slh_public_key ->
    slh_message -> slh_signature -> option (nat * tcr_msg) :=
  fun keys pk cm sg =>
    match pcase keys pk cm sg with
    | Some (ChainColl k u v, a, i, d, d', x) =>
        Some (index (slh_wots_hash_tweak a i k) (ptl pk.1 keys), tval u)
    | _ => None
    end.

Lemma forgery_path_ok pk cm sg idx node hs :
  slh_forgery_path pk cm sg = Some (idx, node, hs) ->
  size hs = slh_layer_count /\
  idx < expn 2 (muln slh_xmss_height slh_layer_count).
Proof.
rewrite /slh_forgery_path.
case: (size cm.1 <= 255) => //.
case: ((size sg == SPHX_SIGNATURE_SIZE) && _) => //.
case hd: (slh_dsa_digest_message _ _ _ _) => [[digest tree] leaf].
cbv zeta iota.
move=> [<- _ <-].
have [htr hlf] := shrincs_slh_digest_ranges hd.
have ht36 : Z.to_nat (wunsigned tree) < expn 2 36.
{ apply: shrincs_slh_Z_to_nat_lt.
  exact: htr. }
have hl9 : Z.to_nat (wunsigned leaf) < expn 2 9.
{ apply: shrincs_slh_Z_to_nat_lt.
  exact: hlf. }
split; first by rewrite size_tuple.
exact: shrincs_slh_index_bound ht36 hl9.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The honest chain end in the view of [P] *)

Local Transparent ud_lookup.

Lemma entry_exists pp xs keys0 a i n :
  size xs = ud_fcap -> a \in slh_wots_keys -> i < slh_chain_count ->
  n < ud_fpos ->
  exists y, getm (ud_fkeys true pp xs keys0) (ud_address a i n.+1) = Some y.
Proof.
move=> hsz ha hi hn.
have hc := ud_chains_intro a i ha hi.
by rewrite (ud_fkeys_entry pp xs keys0 (zeros 16) (a, i) n hsz hc hn); eexists.
Qed.

Lemma view_end pp xs keys0 a i d y :
  a \in slh_wots_keys -> i < slh_chain_count ->
  d = ud_digit (slh_ud_view ud_fpos (ud_fkeys true pp xs keys0) pp a).1.2 i ->
  0 < d ->
  getm (ud_fkeys true pp xs keys0) (ud_address a i d) = Some y ->
  nth (zeros 16) (slh_ud_view ud_fpos (ud_fkeys true pp xs keys0) pp a).1.1 i =
  shrincs_slh_chain shrincs_slh_table pp a i y d (slh_chain_base.-1 - d).
Proof.
move=> ha hi hd hpos hy.
rewrite /slh_ud_view /= /ud_ends.
rewrite (nth_map 0) ?size_iota // nth_iota // add0n.
rewrite -hd /ud_chain_node /ud_chain_root.
have hdl : d < slh_chain_base by rewrite hd; exact: ud_digit_lt.
have hmin : minn ud_fpos d = d by apply/minn_idPr; rewrite /ud_fpos -ltnS; exact: hdl.
rewrite hmin.
have -> : (d == 0) = false by apply/negbTE; rewrite -lt0n.
by rewrite /ud_lookup hy /=.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The exit *)

Lemma pdrop_some m' M :
  m' != M -> exists i, [/\ pdrop m' M = Some i, i < slh_chain_count &
    ud_digit m' i < ud_digit M i].
Proof.
move=> hne.
have [i hlt] := shrincs_slh_table_antichain hne.
rewrite /pdrop.
case hf: [seq i <- iota 0 slh_chain_count | ud_digit m' i < ud_digit M i]
  => [|j rest].
- have hin : (nat_of_ord i) \in [seq i <- iota 0 slh_chain_count |
    ud_digit m' i < ud_digit M i].
  { by rewrite mem_filter !ud_digit_tnth hlt mem_iota add0n leq0n ltn_ord. }
  by move: hin; rewrite hf.
- exists j.
  have hm : j \in [seq i <- iota 0 slh_chain_count | ud_digit m' i < ud_digit M i]
    by rewrite hf inE eqxx.
  move: hm; rewrite mem_filter mem_iota add0n => /andP [h1 /andP [_ h2]].
  by split.
Qed.

Lemma p_exit xs keys0 pk cm sg :
  size xs = ud_fcap ->
  slh_wf (slh_ud_view ud_fpos (ud_fkeys true pk.1 xs keys0) pk.1) pk cm sg ->
  isSome (slh_pre_wit pcand (ud_fkeys true pk.1 xs keys0) pk cm sg) \/
  isSome (pwit (ud_fkeys true pk.1 xs keys0) pk cm sg).
Proof.
move=> hsz.
set keys := ud_fkeys true pk.1 xs keys0.
rewrite /slh_wf.
case hp: (slh_forgery_path pk cm sg) => [[[idx node] hs]|] //.
rewrite slh_wf_walk_inst.
case hi: (slh_wf_inst _ _ _ _ _ _) => [[[a m'] s]|] //= _.
have [hends hne] := slh_wf_inst_spec hi.
have [hs5 hidx] := forgery_path_ok hp.
have hco : slh_coord_ok a.1.1 a.1.2 a.2.
{ apply: (slh_wf_inst_ok (layer := 0) (index := idx) _ _ hi).
  - by rewrite add0n hs5.
  - by rewrite subn0. }
have ha : a \in slh_wots_keys.
{ move: hco; case: a hi hends hne => [[l t] k] hi hends hne /= /and3P [h1 h2 h3].
  exact: slh_wots_keys_in. }
set M := (slh_ud_view ud_fpos keys pk.1 a).1.2 in hne.
have [i [hdrop hi35 hlt]] := pdrop_some hne.
set d := ud_digit M i.
set d' := ud_digit m' i.
have hdl : d < slh_chain_base by exact: ud_digit_lt.
have hdpos : 0 < d := leq_ltn_trans (leq0n d') hlt.
have hdm1 : d.-1 < ud_fpos by rewrite -ltnS prednK //; exact: hdl.
have [y hy] := @entry_exists pk.1 xs keys0 a i d.-1 hsz ha hi35 hdm1.
rewrite prednK // in hy.
have hcase : pcase keys pk cm sg =
  Some (pext pk.1 a i (nth (zeros 16) (tval s) i)
    (odflt (zeros 16) (getm keys (ud_address a i d))) d' d, a, i, d, d',
    nth (zeros 16) (tval s) i).
{ by rewrite /pcase hp hi /= hdrop. }
have hy' : odflt (zeros 16) (getm keys (ud_address a i d)) = y by rewrite hy.
have hch : shrincs_slh_chain shrincs_slh_table pk.1 a i (nth (zeros 16) (tval s) i)
    d' (slh_chain_base.-1 - d') =
  shrincs_slh_chain shrincs_slh_table pk.1 a i y d (slh_chain_base.-1 - d).
{ have e1 := @view_end pk.1 xs keys0 a i d y ha hi35 erefl hdpos hy.
  rewrite -e1 -hends.
  have hio : i < slh_chain_count := hi35.
  rewrite -[i]/(nat_of_ord (Ordinal hio)) -!tnth_nth.
  rewrite /shrincs_slh_wots_ends_of_sig tnth_mktuple.
  have e : d' = nat_of_ord (tnth (slh_encode shrincs_slh_table m') (Ordinal hio))
    := ud_digit_tnth m' (Ordinal hio).
  by rewrite e. }
have hex := @chain_exit pk.1 a i (nth (zeros 16) (tval s) i) y d' d hlt hdl hch.
rewrite hy' in hcase.
case hc: (pext pk.1 a i (nth (zeros 16) (tval s) i) y d' d) => [k u v|].
- right.
  by rewrite /pwit hcase hc.
- left.
  rewrite hc in hex.
  have hai : (a, i) \in ud_chains := ud_chains_intro a i ha hi35.
  have hfa := ud_nth_schedule (a, i) d.-1 hai hdm1.
  have hft := ud_nth_tweak (a, i) d.-1 hai hdm1.
  have hjl := ud_fidx_lt (a, i) d.-1 hai hdm1.
  rewrite /slh_pre_wit /pcand hcase hc.
  cbv iota beta.
  set j := ud_fidx (a, i) d.-1.
  have hcond : ((j < ud_fcap) && (getm keys (ud_fa j) ==
    Some (Th pk.1 (ud_ft j) (tval (shrincs_slh_chain shrincs_slh_table pk.1 a i
      (nth (zeros 16) (tval s) i) d' (d.-1 - d')))))) = true.
  { by rewrite hjl hfa hft prednK // hy hex eqxx. }
  rewrite hcond.
  exact: erefl.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The targets and the tweak list of the view *)

Local Opaque slh_layer_trees.

Lemma idx_bound l t q :
  l < slh_layer_count -> t < slh_layer_trees l ->
  q < expn 2 slh_xmss_height ->
  addn (muln t (expn 2 slh_xmss_height)) q < pnm l.
Proof.
move=> hl ht hq.
have hb := idx_lt (expn 2 slh_xmss_height) q t (slh_layer_trees l) hq ht.
case: l hl ht hb => [|l] hl ht hb.
- rewrite /pnm /=.
  by rewrite (mulnC (slh_layer_trees 0)).
- have hl4 : l < 4 by exact: hl.
  rewrite /pnm /=.
  by rewrite (layer_trees_step l hl4).
Qed.

Lemma key_idx_lt k :
  k \in slh_wots_keys ->
  addn (muln k.1.2 (expn 2 slh_xmss_height)) k.2 < pnm k.1.1.
Proof.
move=> hk.
have [hl ht hq] := slh_wots_keys_range k hk.
exact: idx_bound.
Qed.

Local Opaque pvis pxkeys.

Lemma flatten_in_ext {A : eqType} {B : Type} (s : seq A) (f g : A -> seq B) :
  (forall x, x \in s -> f x = g x) ->
  flatten (map f s) = flatten (map g s).
Proof.
elim: s => [|x s ih] h //=.
rewrite (h x (mem_head _ _)).
have h2 : forall y, y \in s -> f y = g y.
{ move=> y hy; apply: h; by rewrite inE hy orbT. }
by rewrite (ih h2).
Qed.

Section Targets.
Context (xs : seq (bytes 16)) (keys0 : shrincs_slh_secret_table)
  (pp : bytes 16) (hsz : size xs = ud_fcap).
Let keys := ud_fkeys true pp xs keys0.

Lemma pmsg_val_view k :
  k \in slh_wots_keys ->
  pmsg_val xs keys0 (pvm0 keys0) pp k.1.1
    (addn (muln k.1.2 (expn 2 slh_xmss_height)) k.2) =
  ud_msg ud_fpos (ud_lookup keys) keys pp k.1.1
    (addn (muln k.1.2 (expn 2 slh_xmss_height)) k.2).
Proof.
move=> hk.
have [hl _ _] := slh_wots_keys_range k hk.
apply: (pmsg_val_ud xs keys0 hsz pp (pvm0 keys0)).
- move=> idx _; exact: esym (ud_msg0_val pp xs keys0 idx).
- exact: ltnW hl.
- exact: key_idx_lt.
Qed.

Lemma unzip1_targets :
  unzip1 (class_calls slh_wots_chain_class (pcalls pp xs keys0)) = ptl pp keys.
Proof.
rewrite pcalls_class /unzip1 map_flatten -map_comp /ptl.
apply: flatten_in_ext => k hk.
rewrite /comp /pkc.
have -> : [seq c.1 | c <- _] = _ := unzip1_pends pp k _ xs keys0.
by rewrite (pmsg_val_view (pvis_top_keys k hk)).
Qed.
End Targets.

(* ------------------------------------------------------------------ *)
(** ** Facts of the chain case *)

Lemma pcase_facts xs keys0 pk cm sg cc a i d d' x :
  size xs = ud_fcap ->
  pcase (ud_fkeys true pk.1 xs keys0) pk cm sg = Some (cc, a, i, d, d', x) ->
  exists y,
    a \in slh_wots_keys /\ i < slh_chain_count /\ 0 < d /\
    d < slh_chain_base /\ d' < d /\
    d = ud_digit (slh_ud_view ud_fpos (ud_fkeys true pk.1 xs keys0) pk.1 a).1.2 i /\
    getm (ud_fkeys true pk.1 xs keys0) (ud_address a i d) = Some y /\
    shrincs_slh_chain shrincs_slh_table pk.1 a i x d' (slh_chain_base.-1 - d') =
      shrincs_slh_chain shrincs_slh_table pk.1 a i y d (slh_chain_base.-1 - d) /\
    cc = pext pk.1 a i x y d' d.
Proof.
move=> hsz.
set keys := ud_fkeys true pk.1 xs keys0.
rewrite /pcase.
case hp: (slh_forgery_path pk cm sg) => [[[idx node] hs]|] //.
case hi: (slh_wf_inst _ _ _ _ _ _) => [[[a0 m'] s]|] //=.
set M := (slh_ud_view ud_fpos keys pk.1 a0).1.2.
case hdrop: (pdrop m' M) => [i0|] //.
move=> [<- <- <- <- <- <-].
have [hends hne] := slh_wf_inst_spec hi.
have [hs5 hidx] := forgery_path_ok hp.
have hco : slh_coord_ok a0.1.1 a0.1.2 a0.2.
{ apply: (slh_wf_inst_ok (layer := 0) (index := idx) _ _ hi).
  - by rewrite add0n hs5.
  - by rewrite subn0. }
have ha : a0 \in slh_wots_keys.
{ move: hco; case: a0 hi hends hne M hdrop => [[l t] k] hi hends hne M hdrop /= /and3P [h1 h2 h3].
  exact: slh_wots_keys_in. }
have [i1 [hdrop' hi35 hlt]] := pdrop_some hne.
have e : i1 = i0 by move: hdrop'; rewrite hdrop => [[]].
subst i1.
set e0 := ud_digit M i0.
set e0' := ud_digit m' i0.
have hdl : e0 < slh_chain_base by exact: ud_digit_lt.
have hdpos : 0 < e0 := leq_ltn_trans (leq0n e0') hlt.
have hdm1 : e0.-1 < ud_fpos by rewrite -ltnS prednK //; exact: hdl.
have [y hy] := @entry_exists pk.1 xs keys0 a0 i0 e0.-1 hsz ha hi35 hdm1.
rewrite prednK // in hy.
exists y.
have hy' : odflt (zeros 16) (getm keys (ud_address a0 i0 e0)) = y by rewrite hy.
rewrite hy'.
have hch : shrincs_slh_chain shrincs_slh_table pk.1 a0 i0 (nth (zeros 16) (tval s) i0)
    e0' (slh_chain_base.-1 - e0') =
  shrincs_slh_chain shrincs_slh_table pk.1 a0 i0 y e0 (slh_chain_base.-1 - e0).
{ have e1 := @view_end pk.1 xs keys0 a0 i0 e0 y ha hi35 erefl hdpos hy.
  rewrite -e1 -hends.
  have hio : i0 < slh_chain_count := hi35.
  rewrite -[i0]/(nat_of_ord (Ordinal hio)) -!tnth_nth.
  rewrite /shrincs_slh_wots_ends_of_sig tnth_mktuple.
  have e2 : e0' = nat_of_ord (tnth (slh_encode shrincs_slh_table m') (Ordinal hio))
    := ud_digit_tnth m' (Ordinal hio).
  by rewrite e2. }
(repeat split) => //.

Qed.

(* ------------------------------------------------------------------ *)
(** ** The witness is a collision at a committed target *)

Lemma unzip1_uniq_eq (s : seq tcr_call) c e :
  uniq (unzip1 s) -> c \in s -> e \in s -> c.1 = e.1 -> c = e.
Proof.
elim: s => [|x s ih] //= /andP [hn hu].
rewrite !inE => /orP [/eqP hc | hc] /orP [/eqP he | he] h1.
- by rewrite hc he.
- exfalso; move: hn; rewrite -hc h1 => /negP; apply.
  by apply/mapP; exists e.
- exfalso; move: hn; rewrite -he -h1 => /negP; apply.
  by apply/mapP; exists c.
- exact: ih.
Qed.

Lemma qnth_index_tweak (s : seq tcr_call) c :
  uniq (unzip1 s) -> c \in s ->
  qnth s (index c.1 (unzip1 s)) = Some c.
Proof.
move=> hu hc.
have hin : c.1 \in unzip1 s by apply/mapP; exists c.
have hlt : index c.1 (unzip1 s) < size s.
{ by rewrite -(size_map (fun p : tcr_call => p.1) s) index_mem. }
rewrite /qnth (drop_nth c hlt) /=.
congr Some.
apply: (unzip1_uniq_eq hu); first exact: mem_nth.
- exact: hc.
- by rewrite -(nth_map c c.1 (fun p : tcr_call => p.1) hlt) nth_index.
Qed.

Section Honest.
Context (xs : seq (bytes 16)) (keys0 : shrincs_slh_secret_table)
  (pp : bytes 16) (hsz : size xs = ud_fcap).
Let keys := ud_fkeys true pp xs keys0.

Lemma honest_call_mem a i d k y :
  a \in slh_wots_keys -> i < slh_chain_count ->
  d = ud_digit (slh_ud_view ud_fpos keys pp a).1.2 i -> 0 < d ->
  d <= k -> k < slh_chain_base.-1 ->
  getm keys (ud_address a i d) = Some y ->
  hcall_trace (shrincs_slh_wots_hash_address a i k)
    [:: shrincs_slh_chain shrincs_slh_table pp a i y d (k - d)]
  \in class_calls slh_wots_chain_class (pcalls pp xs keys0).
Proof.
move=> ha hi hd hpos hdk hk hy.
rewrite pcalls_class.
apply/flatten_mapP; exists a; first exact: pvis_complete.
rewrite /pkc /pends_trace.
apply/flatten_mapP.
set mm := pmsg_val xs keys0 (pvm0 keys0) pp a.1.1
  (addn (muln a.1.2 (expn 2 slh_xmss_height)) a.2).
have hmm : mm = (slh_ud_view ud_fpos keys pp a).1.2 := @pmsg_val_view xs keys0 pp hsz a ha.
exists i.
- by rewrite mem_iota add0n leq0n hi.
- rewrite -/mm /pchain_trace mem_cat; apply/orP; right.
  rewrite hmm -hd /chain_trace.
  apply/mapP; exists (k - d).
  + rewrite mem_iota add0n leq0n /=.
    have hd15 : d <= slh_chain_base.-1 := leq_trans hdk (ltnW hk).
    rewrite -(ltn_add2l d) subnKC //.
    by rewrite subnKC //.
  + have hd15 : d <= slh_chain_base.-1 := leq_trans hdk (ltnW hk).
    have hdm1 : d.-1 < ud_fpos.
    { by rewrite -ltnS prednK //; exact: (leq_ltn_trans hdk (ltnW (ltnW hk))). }
    have hc := ud_chains_intro a i ha hi.
    have ent := ud_fkeys_entry pp xs keys0 (zeros 16) (a, i) d.-1 hsz hc hdm1.
    rewrite prednK // in ent.
    have hy2 : y = Th pp (slh_wots_hash_tweak a i d.-1) (nth (zeros 16) xs (ud_fidx (a, i) d.-1)).
    { by move: ent; rewrite /= hy => -[]. }
    have hd0 : (d == 0) = false by apply/negbTE; rewrite -lt0n.
    rewrite subnKC // /pxval /pchain_start hd0 -hy2.
    reflexivity.
Qed.
End Honest.

Lemma pwit_ok xs keys0 pk cm sg j m :
  size xs = ud_fcap ->
  pwit (ud_fkeys true pk.1 xs keys0) pk cm sg = Some (j, m) ->
  exists t m0,
    [/\ qnth (class_calls slh_wots_chain_class (pcalls pk.1 xs keys0)) j = Some (t, m0),
        m != m0 & Th pk.1 t m = Th pk.1 t m0].
Proof.
move=> hsz.
rewrite /pwit.
case hc: (pcase (ud_fkeys true pk.1 xs keys0) pk cm sg)
  => [[[[[[cc a] i] d] d'] x]|] //.
case: cc hc => [k u v|] hc //.
move=> [<- <-].
have [y [ha [hi [hpos [hdl [hlt [hd [hy [hch hcc]]]]]]]]] :=
  @pcase_facts xs keys0 pk cm sg _ a i d d' x hsz hc.
have hex := @chain_exit pk.1 a i x y d' d hlt hdl hch.
rewrite -hcc in hex.
case: hex => hdk hk hv hne hth.
exists (slh_wots_hash_tweak a i k), (tval v).
split.
- have hu := pcalls_fresh xs keys0 pk.1.
  have hmem := @honest_call_mem xs keys0 pk.1 hsz a i d k y ha hi hd hpos hdk hk hy.
  rewrite -hv in hmem.
  rewrite -(@unzip1_targets xs keys0 pk.1 hsz).
  exact: (qnth_index_tweak hu hmem).
- apply: contra hne => /eqP h.
  by apply/eqP; exact: val_inj h.
- exact: hth.
Qed.
