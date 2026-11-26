(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.pfresh

    The keys visited by the pre-reveal universe of the world [P] are
    pairwise distinct and are keys of the virtual hypertree. *)

From mathcomp Require Import word_ssrZ word reals.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.model bridge.table wots.schedule wots.universe wots.classes sampling.th_form sampling.kprog
  sampling.tcr_service fors.universe ud.final ud.model ud.games ud.puniverse.

#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Arguments slh_xmss_height : simpl never.
#[local] Arguments hcall_trace : simpl never.

Section PxUniq.
Context (mk : nat -> seq shrincs_slh_coord) (l t : nat).
Let E := expn 2 slh_xmss_height.

Context (mk_uniq : forall q, q < E -> uniq (mk (addn (muln t E) q))).
Context (mk_disj : forall q q' k, q < E -> q' < E -> q != q' ->
  k \in mk (addn (muln t E) q) -> k \in mk (addn (muln t E) q') -> False).
Context (mk_layer : forall q k, q < E -> k \in mk (addn (muln t E) q) ->
  k.1.1 != l).

Lemma pxkeys_uniq h q : q.+1 * expn 2 h <= E -> uniq (pxkeys mk l t h q).
Proof.
elim: h q => [|h ih] q hq.
- rewrite expn0 muln1 in hq.
  rewrite /= cat_uniq (mk_uniq q hq) /= andbT.
  rewrite orbF; apply/negP => hin.
  have := mk_layer q _ hq hin.
  by rewrite /= eqxx.
- have e : q.+1 * expn 2 h.+1 = q.*2.+2 * expn 2 h
    by rewrite expnS mulnA muln2 doubleS.
  rewrite e in hq.
  have hq0 : q.*2.+1 * expn 2 h <= E :=
    leq_trans (leq_mul (leqnSn _) (leqnn _)) hq.
  have hq1 : q.*2.+1.+1 * expn 2 h <= E := hq.
  rewrite /= cat_uniq (ih _ hq0) (ih _ hq1) /= andbT.
  apply/hasPn => k hk2.
  apply/negP => hk1.
  have [q1 [a1 a2 a3]] := pxkeys_mem mk l t h q.*2.+1 k hk2.
  have [q2 [b1 b2 b3]] := pxkeys_mem mk l t h q.*2 k hk1.
  have lt21 : q2 < q1 := leq_trans b2 a1.
  have hq1' : q1 < E.
  { apply: leq_trans a2 _.
    exact: hq. }
  have hq2' : q2 < E := ltn_trans lt21 hq1'.
  case: a3 => a3; case: b3 => b3.
  + rewrite a3 in b3; case: b3 => e'.
    by rewrite e' ltnn in lt21.
  + by have := mk_layer q2 k hq2' b3; rewrite a3 /= eqxx.
  + by have := mk_layer q1 k hq1' a3; rewrite b3 /= eqxx.
  + exact: (mk_disj q2 q1 k hq2' hq1' (negbT (ltn_eqF lt21)) b3 a3).
Qed.
End PxUniq.

(* ------------------------------------------------------------------ *)
(** ** The keys visited by the universe of a message *)

Arguments pxkeys : simpl never.

Fixpoint pvis (l : nat) : nat -> seq shrincs_slh_coord :=
  match l with
  | 0 => fun _ => [::]
  | l'.+1 => fun idx => pxkeys (pvis l') l' idx slh_xmss_height 0
  end.

#[local] Abbreviation EE := (expn 2 slh_xmss_height).

Lemma pvis_range l idx k :
  k \in pvis l idx ->
  exists l' t' q', [/\ k = (l', t', q'), l' < l,
    idx * expn EE (l - l'.+1) <= t' & t' < idx.+1 * expn EE (l - l'.+1)].
Proof.
elim: l idx => [|l ih] idx //=.
move=> hk.
have [q' [h1 h2 h3]] := pxkeys_mem (pvis l) l idx slh_xmss_height 0 k hk.
case: h3 => h3.
- exists l, idx, q'; split.
  + exact: h3.
  + exact: ltnSn.
  + by rewrite subnn expn0 muln1.
  + by rewrite subnn expn0 muln1.
- have [l' [t' [q'' [e hl hlo hhi]]]] := ih _ h3.
  have es : l.+1 - l'.+1 = (l - l'.+1).+1 by rewrite subSn.
  exists l', t', q''; split.
  + exact: e.
  + by rewrite ltnS ltnW.
  + rewrite es expnS.
    apply: leq_trans _ hlo.
    rewrite mulnA.
    apply: leq_mul _ (leqnn _).
    by rewrite leq_addr.
  + rewrite es expnS.
    apply: ltn_leq_trans hhi _.
    rewrite mulnA.
    apply: leq_mul _ (leqnn _).
    rewrite mul1n in h2.
    by rewrite mulSn [EE + _]addnC ltn_add2l.
Qed.

Lemma pvis_layer l idx k : k \in pvis l idx -> k.1.1 < l.
Proof.
by case/pvis_range => l' [t' [q' [-> hl _ _]]].
Qed.

Lemma pvis_wots l idx :
  l <= slh_layer_count -> idx < slh_layer_trees l.-1 ->
  forall k, k \in pvis l idx -> k \in slh_wots_keys.
Proof.
elim: l idx => [|l ih] idx hl hidx k //=.
move=> hk.
have hl' : l < slh_layer_count := hl.
have [q' [h1 h2 h3]] := pxkeys_mem (pvis l) l idx slh_xmss_height 0 k hk.
rewrite mul1n in h2.
case: h3 => h3.
- rewrite h3.
  exact: slh_wots_keys_in.
- case: l ih hl hl' hidx h3 hk => [|l] ih hl hl' hidx h3 hk //=.
  apply: (ih (addn (muln idx EE) q') (ltnW hl') _ k h3).
  have hb := idx_lt EE q' idx (slh_layer_trees l.+1) h2 hidx.
  have es := layer_trees_step l hl'.
  rewrite /= es.
  exact: hb.
Qed.

Lemma range_disj P i j t : i < j -> j * P <= t -> t < i.+1 * P -> False.
Proof.
move=> hij hj ht.
have h : i.+1 * P <= j * P := leq_mul hij (leqnn _).
by have := leq_trans h hj; rewrite leqNgt ht.
Qed.

Lemma pvis_uniq l idx :
  l <= slh_layer_count -> idx < slh_layer_trees l.-1 -> uniq (pvis l idx).
Proof.
elim: l idx => [|l ih] idx hl hidx //=.
have hl' : l < slh_layer_count := hl.
apply: (pxkeys_uniq (pvis l) l idx) => //.
- move=> q hq.
  case: l ih hl hl' hidx => [|l] ih hl hl' hidx //=.
  apply: ih (ltnW hl') _.
  have hb := idx_lt EE q idx (slh_layer_trees l.+1) hq hidx.
  by rewrite /= (layer_trees_step l hl').
- move=> q q' k hq hq' hne hk hk'.
  have [l1 [t1 [q1 [e1 _ lo1 hi1]]]] := pvis_range _ _ _ hk.
  have [l2 [t2 [q2 [e2 _ lo2 hi2]]]] := pvis_range _ _ _ hk'.
  have e := etrans (esym e1) e2.
  injection e as e12 e3 e4.
  subst l2 t2 q2.
  have hqq : q < q' \/ q' < q.
  { by move: hne; rewrite neq_ltn => /orP []; [left | right]. }
  case: hqq => hlt.
  + apply: (range_disj _ (idx * EE + q) (idx * EE + q') t1 _ lo2 hi1).
    by rewrite ltn_add2l.
  + apply: (range_disj _ (idx * EE + q') (idx * EE + q) t1 _ lo1 hi2).
    by rewrite ltn_add2l.
- move=> q k hq hk.
  have := pvis_layer _ _ _ hk.
  by rewrite ltn_neqAle => /andP [/negbTE ->].
Qed.

(* ------------------------------------------------------------------ *)
(** ** Calls outside the chain class *)

Lemma th_tweak_not_fclass ad :
  ad.1.1.1.2 != 0 -> slh_hash_tag ad -> ~~ slh_wots_chain_class (slh_th_tweak ad).
Proof.
case: ad => [[[[[layer tree] tag] keypair] x] y] /= h ht.
rewrite /slh_wots_chain_class /slh_wots_hash_class.
case: tag h ht => [|[|[|[|[|tag]]]]] h ht //=.
Qed.

Lemma fclass_fors a h i nodes :
  slh_wots_chain_class (hcall_trace (shrincs_slh_fors_address a h i) nodes).1 = false.
Proof.
rewrite /slh_wots_chain_class /slh_wots_hash_class /=.
by rewrite (erefl : (SL_FORS_TREE == SL_WOTS_TW_HASH) = false).
Qed.

Lemma fclass_fors_roots a nodes :
  slh_wots_chain_class (hcall_trace (shrincs_slh_fors_roots_address a) nodes).1 = false.
Proof.
rewrite /slh_wots_chain_class /slh_wots_hash_class /=.
by rewrite (erefl : (SL_FORS_ROOTS == SL_WOTS_TW_HASH) = false).
Qed.

Lemma fclass_pk a nodes :
  slh_wots_chain_class (hcall_trace (shrincs_slh_wots_pk_address a) nodes).1 = false.
Proof.
rewrite /slh_wots_chain_class /slh_wots_hash_class /=.
by rewrite (erefl : (SL_WOTS_TW_PK == SL_WOTS_TW_HASH) = false).
Qed.

Lemma fclass_xmss a h i nodes :
  slh_wots_chain_class (hcall_trace (shrincs_slh_xmss_address a h i) nodes).1 = false.
Proof.
rewrite /slh_wots_chain_class /slh_wots_hash_class /=.
by rewrite (erefl : (SL_XMSS_TREE == SL_WOTS_TW_HASH) = false).
Qed.

Lemma fors_node_trace_nofclass pp keys a h i :
  class_calls slh_wots_chain_class (slh_fors_node_trace pp keys a h i) = [::].
Proof.
elim: h i => [|h ih] i.
- rewrite /class_calls; cbn [slh_fors_node_trace filter].
  by rewrite fclass_fors.
- rewrite /class_calls; cbn [slh_fors_node_trace].
  rewrite !filter_cat.
  rewrite /class_calls in ih.
  rewrite !ih; cbn [filter].
  by rewrite fclass_fors.
Qed.

Lemma fors_nodes_nofclass pp keys a H (l : seq nat) :
  class_calls slh_wots_chain_class
    (flatten [seq slh_fors_node_trace pp keys a H j | j <- l]) = [::].
Proof.
elim: l => [|j js ih] //=.
have h1 := fors_node_trace_nofclass pp keys a H j.
rewrite /class_calls filter_cat.
rewrite /class_calls in ih h1.
by rewrite ih h1.
Qed.

Lemma fors_inst_trace_nofclass pp keys a :
  class_calls slh_wots_chain_class (slh_fors_inst_trace pp keys a) = [::].
Proof.
have h := fors_nodes_nofclass pp keys a slh_fors_height (iota 0 slh_fors_count).
rewrite /slh_fors_inst_trace /class_calls filter_cat.
rewrite /class_calls in h.
rewrite h /slh_fors_roots_call; cbn [filter cat].
by rewrite fclass_fors_roots.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The chain calls of one key *)

Lemma hcall_chain_tweak a i s nodes :
  (hcall_trace (shrincs_slh_wots_hash_address a i s) nodes).1 =
  slh_wots_hash_tweak a i s.
Proof. by []. Qed.

Lemma fclass_wots a i n :
  n < ud_fpos -> slh_wots_chain_class (slh_wots_hash_tweak a i n).
Proof.
move=> hn.
rewrite /slh_wots_chain_class slh_wots_hash_tweak_class andTb.
apply/hasP; exists n; first by rewrite mem_iota add0n hn leq0n.
by rewrite /slh_wots_hash_tweak /= eqxx.
Qed.

(** The positions of the targets of a chain of digit [d]. *)
Definition pcpos (d : nat) : seq nat :=
  (if d == 0 then [::] else [:: d.-1]) ++ iota d (slh_chain_base.-1 - d).

Lemma pcpos_lt d n : d < slh_chain_base -> n \in pcpos d -> n < ud_fpos.
Proof.
move=> hd.
rewrite /pcpos mem_cat => /orP [].
- case: d hd => [|d] hd //=.
  rewrite inE => /eqP ->.
  exact: hd.
- rewrite mem_iota => /andP [h1 h2].
  have hd' : d <= slh_chain_base.-1 by rewrite -ltnS prednK.
  by move: h2; rewrite (subnKC hd').
Qed.

Lemma pcpos_uniq d : d < slh_chain_base -> uniq (pcpos d).
Proof.
move=> hd.
rewrite /pcpos.
case h0: (d == 0) => /=; first exact: iota_uniq.
rewrite iota_uniq andbT mem_iota.
apply/negP => /andP [h1 _].
have hpos : 0 < d by rewrite lt0n h0.
have hd1 : d.-1 < d by rewrite prednK.
by have := leq_trans hd1 h1; rewrite ltnn.
Qed.

Lemma size_pcpos d : d < slh_chain_base -> size (pcpos d) <= ud_fpos.
Proof.
move=> hd.
rewrite /pcpos size_cat size_iota.
case h0: (d == 0) => /=.
- by rewrite (eqP h0) subn0.
- have hpos : 0 < d by rewrite lt0n h0.
  have h : slh_chain_base.-1 - d < slh_chain_base.-1 by rewrite ltn_subrL hpos.
  exact: h.
Qed.

Lemma unzip1_pchain pp a i d sec x :
  unzip1 (pchain_trace pp a i d sec x) =
  [seq slh_wots_hash_tweak a i n | n <- pcpos d].
Proof.
rewrite /pchain_trace /unzip1 map_cat.
rewrite -/(unzip1 (chain_trace _ _ _ _ _ _)) unzip1_chain_trace.
rewrite /pcpos map_cat.
congr (_ ++ _).
- by case: (d == 0).
- have e : iota d (slh_chain_base.-1 - d) =
    map (addn d) (iota 0 (slh_chain_base.-1 - d)) by rewrite -iotaDl addn0.
  by rewrite e -map_comp.
Qed.

Lemma pchain_trace_fclass pp a i d sec x :
  d < slh_chain_base ->
  all (fun c => slh_wots_chain_class c.1) (pchain_trace pp a i d sec x).
Proof.
move=> hd.
apply/allP => c hc.
have : c.1 \in unzip1 (pchain_trace pp a i d sec x) := map_f _ hc.
rewrite unzip1_pchain => /mapP [n hn ->].
exact: fclass_wots _ _ _ (pcpos_lt d n hd hn).
Qed.

Definition ptweaks (a : shrincs_slh_coord) (ds : nat -> nat) : seq tweak :=
  flatten [seq [seq slh_wots_hash_tweak a i n | n <- pcpos (ds i)]
    | i <- iota 0 slh_chain_count].

Lemma unzip1_pends pp a m xs keys0 :
  unzip1 (pends_trace pp a m xs keys0) = ptweaks a (ud_digit m).
Proof.
rewrite /pends_trace /ptweaks /unzip1 map_flatten -map_comp.
apply: flatten_map_ext => i.
exact: unzip1_pchain.
Qed.

Lemma pends_trace_fclass pp a m xs keys0 :
  all (fun c => slh_wots_chain_class c.1) (pends_trace pp a m xs keys0).
Proof.
rewrite /pends_trace.
apply/allP => c /flattenP [l /mapP [i _ ->] hc].
exact: (allP (pchain_trace_fclass pp a i _ _ _ (ud_digit_lt m i)) c hc).
Qed.

Lemma ptweaks_mem a ds e :
  (forall i, ds i < slh_chain_base) ->
  e \in ptweaks a ds ->
  exists i n, [/\ i < slh_chain_count, n < ud_fpos &
    e = slh_wots_hash_tweak a i n].
Proof.
move=> hds.
rewrite /ptweaks => /flatten_mapP [i hi /mapP [n hn ->]].
exists i, n; split => //.
- by move: hi; rewrite mem_iota add0n => /andP [_ h].
- exact: pcpos_lt (hds i) hn.
Qed.

Lemma ptweaks_uniq a ds :
  slh_coord_wf a -> (forall i, ds i < slh_chain_base) -> uniq (ptweaks a ds).
Proof.
move=> hw hds.
rewrite /ptweaks.
have hb : forall k, k \in iota 0 slh_chain_count -> k < 256.
{ move=> k hk.
  move: hk; rewrite mem_iota add0n => /andP [_ h].
  exact: ltn_trans h slh_chain_count_lt. }
apply: (uniq_flatten_map _ _ (iota_uniq 0 slh_chain_count)).
- move=> i hi.
  rewrite map_inj_in_uniq; last exact: pcpos_uniq (hds i).
  move=> n n' hn hn' he.
  have lt n0 (h : n0 \in pcpos (ds i)) : n0 < 256 :=
    ltn_trans (pcpos_lt _ _ (hds i) h) (isT : ud_fpos < 256).
  have [_ _ e] := wots_tweak_inj hw hw (hb _ hi) (hb _ hi) (lt _ hn) (lt _ hn') he.
  exact: e.
- move=> i i' e hi hi' he he'.
  move/mapP: he => [n hn ->] in he'.
  move/mapP: he' => [n' hn' he'].
  have lt j (h : j \in pcpos (ds i)) : j < 256 :=
    ltn_trans (pcpos_lt _ _ (hds i) h) (isT : ud_fpos < 256).
  have lt' j (h : j \in pcpos (ds i')) : j < 256 :=
    ltn_trans (pcpos_lt _ _ (hds i') h) (isT : ud_fpos < 256).
  have [_ hii _] := wots_tweak_inj hw hw (hb _ hi) (hb _ hi') (lt _ hn) (lt' _ hn') he'.
  exact: hii.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The class calls of the universe *)

Section PClass.
Context (xs : seq (bytes 16)) (keys0 : shrincs_slh_secret_table).

Lemma pleaf_class pp a m :
  class_calls slh_wots_chain_class (pleaf_trace pp a m xs keys0) =
  pends_trace pp a m xs keys0.
Proof.
rewrite /pleaf_trace /class_calls filter_cat.
have -> : [seq c <- pends_trace pp a m xs keys0 | slh_wots_chain_class c.1] =
  pends_trace pp a m xs keys0 := all_filterP (pends_trace_fclass pp a m xs keys0).
cbn [filter].
by rewrite fclass_pk cats0.
Qed.

Lemma pxkeys_0 mk l t q :
  pxkeys mk l t 0 q = mk (addn (muln t (expn 2 slh_xmss_height)) q) ++ [:: (l, t, q)].
Proof. by []. Qed.

Lemma pxkeys_S mk l t h q :
  pxkeys mk l t h.+1 q = pxkeys mk l t h q.*2 ++ pxkeys mk l t h q.*2.+1.
Proof. by []. Qed.

Lemma pxnode_trace_0 pp l msgv trm t q :
  pxnode_trace xs keys0 pp l msgv trm t 0 q =
  trm (addn (muln t (expn 2 slh_xmss_height)) q) ++
  pleaf_trace pp (l, t, q) (msgv (addn (muln t (expn 2 slh_xmss_height)) q)) xs keys0.
Proof. by []. Qed.

Lemma pxnode_trace_S pp l msgv trm t h q :
  pxnode_trace xs keys0 pp l msgv trm t h.+1 q =
  pxnode_trace xs keys0 pp l msgv trm t h q.*2 ++
  pxnode_trace xs keys0 pp l msgv trm t h q.*2.+1 ++
  [:: hcall_trace (shrincs_slh_xmss_address (l, t, 0) h.+1 q)
        [:: pxnode_val xs keys0 pp l msgv t h q.*2;
            pxnode_val xs keys0 pp l msgv t h q.*2.+1]].
Proof. by []. Qed.

Lemma pxnode_class pp l msgv trm t mk (f : shrincs_slh_coord -> seq tcr_call) :
  (forall idx, class_calls slh_wots_chain_class (trm idx) = flatten (map f (mk idx))) ->
  (forall q, f (l, t, q) =
    pends_trace pp (l, t, q) (msgv (addn (muln t (expn 2 slh_xmss_height)) q))
      xs keys0) ->
  forall h q,
  class_calls slh_wots_chain_class (pxnode_trace xs keys0 pp l msgv trm t h q) =
  flatten (map f (pxkeys mk l t h q)).
Proof.
move=> htr hf.
elim=> [|h ih] q.
- rewrite pxnode_trace_0 pxkeys_0 /class_calls filter_cat.
  rewrite /class_calls in htr.
  rewrite htr -/(class_calls _ _) pleaf_class map_cat flatten_cat /= cats0 hf.
  by [].
- rewrite pxnode_trace_S pxkeys_S /class_calls !filter_cat.
  rewrite /class_calls in ih.
  rewrite !ih map_cat flatten_cat; cbn [filter].
  by rewrite fclass_xmss cats0.
Qed.

End PClass.

Section PMsgClass.
Context (xs : seq (bytes 16)) (keys0 : shrincs_slh_secret_table)
  (vm0 : nat -> bytes 16 -> bytes 16) (tr0 : nat -> bytes 16 -> seq tcr_call)
  (htr0 : forall idx pp, class_calls slh_wots_chain_class (tr0 idx pp) = [::]).

Definition pkc (pp : bytes 16) (k : shrincs_slh_coord) : seq tcr_call :=
  pends_trace pp k
    (pmsg_val xs keys0 vm0 pp k.1.1 (addn (muln k.1.2 (expn 2 slh_xmss_height)) k.2))
    xs keys0.

Lemma pmsg_class pp l idx :
  class_calls slh_wots_chain_class (pmsg_trace xs keys0 vm0 tr0 pp l idx) =
  flatten (map (pkc pp) (pvis l idx)).
Proof.
elim: l idx => [|l ih] idx.
- exact: htr0.
- have e : pmsg_trace xs keys0 vm0 tr0 pp l.+1 idx =
    pxnode_trace xs keys0 pp l (pmsg_val xs keys0 vm0 pp l)
      (pmsg_trace xs keys0 vm0 tr0 pp l) idx slh_xmss_height 0 := erefl.
  rewrite e.
  exact: (pxnode_class xs keys0 pp l _ _ idx (pvis l) (pkc pp) ih
    (fun q => erefl) slh_xmss_height 0).
Qed.

End PMsgClass.

(* ------------------------------------------------------------------ *)
(** ** Freshness and budget of the targets of the chain collision hop *)

Section PTargets.
Context (xs : seq (bytes 16)) (keys0 : shrincs_slh_secret_table).

Lemma ptr0_nofclass idx pp :
  class_calls slh_wots_chain_class (ptr0 keys0 idx pp) = [::].
Proof. exact: fors_inst_trace_nofclass. Qed.

Lemma pcalls_class pp :
  class_calls slh_wots_chain_class (pcalls pp xs keys0) =
  flatten (map (pkc xs keys0 (pvm0 keys0) pp) (pvis slh_layer_count 0)).
Proof. exact: (pmsg_class xs keys0 (pvm0 keys0) (ptr0 keys0) ptr0_nofclass pp). Qed.

Lemma pvis_top_keys k : k \in pvis slh_layer_count 0 -> k \in slh_wots_keys.
Proof.
exact: (pvis_wots slh_layer_count 0 (leqnn _)
  (isT : 0 < slh_layer_trees slh_layer_count.-1)).
Qed.

Lemma pcalls_fresh pp :
  uniq (unzip1 (class_calls slh_wots_chain_class (pcalls pp xs keys0))).
Proof.
rewrite pcalls_class /unzip1 map_flatten -map_comp.
apply: (uniq_flatten_map _ _ (pvis_uniq slh_layer_count 0 (leqnn _)
  (isT : 0 < slh_layer_trees slh_layer_count.-1))).
- move=> k hk.
  rewrite /comp /pkc.
  have -> : [seq c.1 | c <- _] = _ := unzip1_pends pp k _ xs keys0.
  exact: ptweaks_uniq (slh_wots_keys_wf _ (pvis_top_keys k hk)) (ud_digit_lt _).
- move=> k k' e hk hk' he he'.
  rewrite /comp /pkc in he he'.
  have e1 : [seq c.1 | c <- _] = _ := unzip1_pends pp k _ xs keys0.
  have e2 : [seq c.1 | c <- _] = _ := unzip1_pends pp k' _ xs keys0.
  rewrite e1 in he; rewrite e2 in he'.
  have [i [n [hi hn he1]]] := ptweaks_mem k _ e (ud_digit_lt _) he.
  have [i' [n' [hi' hn' he2]]] := ptweaks_mem k' _ e (ud_digit_lt _) he'.
  have hb : forall j, j < slh_chain_count -> j < 256.
  { move=> j h.
    exact: ltn_trans h slh_chain_count_lt. }
  have hc : forall j, j < ud_fpos -> j < 256.
  { move=> j h.
    exact: ltn_trans h (isT : ud_fpos < 256). }
  have heq : slh_wots_hash_tweak k i n = slh_wots_hash_tweak k' i' n'
    by rewrite -he1 -he2.
  have [h1 _ _] := wots_tweak_inj (slh_wots_keys_wf _ (pvis_top_keys k hk))
    (slh_wots_keys_wf _ (pvis_top_keys k' hk')) (hb _ hi) (hb _ hi')
    (hc _ hn) (hc _ hn') heq.
  exact: h1.
Qed.

Lemma size_flatten_leq {A : Type} (f : A -> seq tcr_call) (s : seq A) c :
  (forall x, size (f x) <= c) -> size (flatten (map f s)) <= size s * c.
Proof.
move=> hf.
elim: s => [|x s ih] //=.
rewrite size_cat mulSn.
exact: leq_add (hf x) ih.
Qed.

Lemma size_pchain_trace pp a i d sec x :
  d < slh_chain_base -> size (pchain_trace pp a i d sec x) <= ud_fpos.
Proof.
move=> hd.
have e := congr1 size (unzip1_pchain pp a i d sec x).
rewrite /unzip1 !size_map in e.
by rewrite e; exact: size_pcpos hd.
Qed.

Lemma size_pends_trace pp a m :
  size (pends_trace pp a m xs keys0) <= slh_chain_count * ud_fpos.
Proof.
rewrite /pends_trace.
have h := size_flatten_leq (fun i => pchain_trace pp a i (ud_digit m i)
  (ud_secret keys0 a i) (pxval xs a i (ud_digit m i))) (iota 0 slh_chain_count)
  ud_fpos (fun i => size_pchain_trace pp a i _ _ _ (ud_digit_lt m i)).
by rewrite size_iota in h.
Qed.

Lemma budget_arith (s W C F B : nat) :
  s <= W -> F <= B -> s * (C * F) <= W * C * B.
Proof.
move=> hs hf.
rewrite -mulnA.
exact: leq_mul hs (leq_mul (leqnn _) hf).
Qed.

Lemma size_ud_chains_val : size ud_chains = slh_wots_count * slh_chain_count.
Proof.
rewrite /ud_chains.
rewrite (size_flatten_const _ _ slh_chain_count).
- move=> a.
  by rewrite size_map size_iota.
- by rewrite slh_wots_keys_size.
Qed.

Lemma pcalls_budget pp :
  size (class_calls slh_wots_chain_class (pcalls pp xs keys0)) <= ud_fcap.
Proof.
rewrite pcalls_class.
have h1 := size_flatten_leq (pkc xs keys0 (pvm0 keys0) pp) (pvis slh_layer_count 0)
  (slh_chain_count * ud_fpos) (fun k => size_pends_trace pp k _).
apply: leq_trans h1 _.
have hu : size (pvis slh_layer_count 0) <= slh_wots_count.
{ rewrite -slh_wots_keys_size.
  apply: uniq_leq_size.
  - exact: pvis_uniq (leqnn _) (isT : 0 < slh_layer_trees slh_layer_count.-1).
  - exact: pvis_top_keys. }
rewrite /ud_fcap size_ud_chains_val.
exact: (budget_arith _ _ _ _ _ hu (leqnn ud_fpos)).
Qed.

End PTargets.

(* ------------------------------------------------------------------ *)
(** ** Completeness of the visited keys *)

Lemma pxkeys_in mk l t h q q' k :
  q * expn 2 h <= q' -> q' < q.+1 * expn 2 h ->
  (k = (l, t, q') \/ k \in mk (addn (muln t (expn 2 slh_xmss_height)) q')) ->
  k \in pxkeys mk l t h q.
Proof.
elim: h q => [|h ih] q h1 h2 hk.
- rewrite !expn0 !muln1 in h1 h2.
  have e : q' = q.
  { apply/eqP; rewrite eqn_leq; apply/andP; split; [by rewrite -ltnS; exact: h2 | exact: h1]. }
  subst q'.
  rewrite pxkeys_0 mem_cat.
  case: hk => hk; apply/orP.
  + by right; rewrite hk inE eqxx.
  + by left.
- rewrite pxkeys_S mem_cat.
  rewrite -ch1 in h1.
  rewrite -ch2 in h2.
  case hlt: (q' < q.*2.+1 * expn 2 h).
  + apply/orP; left.
    exact: ih q.*2 h1 hlt hk.
  + apply/orP; right.
    move/negbT: hlt; rewrite -leqNgt => hge.
    exact: ih q.*2.+1 hge h2 hk.
Qed.

Lemma pvis_has l idx :
  l <= slh_layer_count -> idx < slh_layer_trees l.-1 ->
  forall l' t' q', l' < l ->
  idx * expn EE (l - l'.+1) <= t' -> t' < idx.+1 * expn EE (l - l'.+1) ->
  q' < EE -> (l', t', q') \in pvis l idx.
Proof.
elim: l idx => [|l ih] idx hl hidx l' t' q' hl' lo hi hq //.
have hl5 : l < slh_layer_count := hl.
rewrite /pvis -/pvis.
have hc : ((l' == l) || (l' < l))%B by rewrite -leq_eqVlt -ltnS.
case/orP: hc => [/eqP heq | hlt].
- (* the key of this layer *)
  subst l'.
  rewrite subnn expn0 !muln1 in lo hi.
  have e : t' = idx by apply/eqP; rewrite eqn_leq lo -ltnS hi.
  subst t'.
  apply: (pxkeys_in (pvis l) l idx slh_xmss_height 0 q').
  + by rewrite mul0n.
  + by rewrite mul1n.
  + by left.
- (* a key below *)
  have hlpos : 0 < l := leq_ltn_trans (leq0n l') hlt.
  set P' := expn EE (l - l'.+1).
  have hP' : 0 < P' by rewrite /P' expn_gt0 expn_gt0.
  set i2 := t' %/ P'.
  have es : l.+1 - l'.+1 = (l - l'.+1).+1 by rewrite subSS -subSn.
  rewrite es expnS in lo hi.
  have e1 : idx * EE <= i2.
  { rewrite /i2 leq_divRL //; rewrite mulnA in lo; exact: lo. }
  have e2 : i2 < idx.+1 * EE.
  { rewrite /i2 ltn_divLR //; rewrite mulnA in hi; exact: hi. }
  have hq' : i2 - idx * EE < EE.
  { by rewrite ltn_subLR // addnC -mulSn. }
  have hi2 : addn (muln idx EE) (i2 - idx * EE) = i2 by rewrite /= subnKC.
  have hl4 : l.-1 < 4.
  { by rewrite -ltnS prednK //; exact: hl5. }
  have hidx' : i2 < slh_layer_trees l.-1.
  { have hb := idx_lt EE (i2 - idx * EE) idx (slh_layer_trees l) hq' hidx.
    rewrite hi2 in hb.
    by rewrite (layer_trees_step l.-1 hl4) prednK. }
  apply: (pxkeys_in (pvis l) l idx slh_xmss_height 0 (i2 - idx * EE)).
  + by rewrite mul0n.
  + by rewrite mul1n.
  + right.
    rewrite hi2.
    apply: (ih i2 (ltnW hl5) hidx' l' t' q' hlt _ _ hq).
    * by rewrite /i2 /P' ?leq_divM.
    * by rewrite -ltn_divLR.
Qed.

Lemma pvis_complete a : a \in slh_wots_keys -> a \in pvis slh_layer_count 0.
Proof.
move=> ha.
have [hl ht hk] := slh_wots_keys_range a ha.
case: a ha hl ht hk => [[l' t'] q'] ha /= hl ht hk.
apply: (pvis_has slh_layer_count 0 (leqnn _) (isT : 0 < slh_layer_trees slh_layer_count.-1)
  l' t' q' hl).
- by rewrite mul0n.
- rewrite mul1n.
  apply: leq_trans ht _.
  rewrite /slh_layer_trees expnM.
  by rewrite -subnDA addn1.
- exact: hk.
Qed.
