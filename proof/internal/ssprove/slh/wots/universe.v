(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.wots.universe

    Pre-reveal programs of the stateless WOTS-TW universe. Every hash call of
    the typed model is routed through [route_call], so one program serves all
    target classes. The traces list the calls in program order and the values
    are the typed model values at the literal hash. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  bridge.table wots.classes wots.schedule.
From Shrincs.internal.ssprove Require Import shape.
From Stdlib Require Import Lia BinInt.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog th_form.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From mathcomp Require Import word_ssrZ word.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

#[local] Arguments smtcr.SMTCR_game : simpl never.
Local Opaque smtcr.SMTCR_game.

(** A typed hash call: the call of its address at the nodes. *)
Definition hcall (cls : tweak -> bool) (ad : shrincs_slh_address)
    (nodes : seq (bytes 16)) : raw_code (bytes 16) :=
  route_call cls (slh_th_tweak ad) (slh_th_message ad nodes).

Definition hcall_trace (ad : shrincs_slh_address) (nodes : seq (bytes 16)) :
    tcr_call :=
  (slh_th_tweak ad, slh_th_message ad nodes).

Section Universe.
Context (cls : tweak -> bool) (p : nat).

Lemma kprog_hcall ad nodes :
  slh_hash_tag ad ->
  kprog cls p (hcall cls ad nodes)
    (fun pp => shrincs_slh_sha256_hash pp ad nodes)
    (fun _ => [:: hcall_trace ad nodes]).
Proof.
move=> ht.
apply: kprog_conv (kprog_route cls p (slh_th_tweak ad) (slh_th_message ad nodes)).
- by move=> pp; exact: esym (shrincs_slh_sha256_hash_Th pp ad nodes ht).
- by [].
Qed.

(* ------------------------------------------------------------------ *)
(** ** One chain *)

Fixpoint chain_prog (a : shrincs_slh_coord) (i s n : nat) (x : bytes 16) :
    raw_code (bytes 16) :=
  match n with
  | 0 => ret x
  | n'.+1 =>
      y ← hcall cls (shrincs_slh_wots_hash_address a i s) [:: x] ;;
      chain_prog a i s.+1 n' y
  end.

Definition chain_trace (pp : bytes 16) (a : shrincs_slh_coord) (i s n : nat)
    (x : bytes 16) : seq tcr_call :=
  [seq hcall_trace (shrincs_slh_wots_hash_address a i (s + j))
    [:: shrincs_slh_chain shrincs_slh_table pp a i x s j] | j <- iota 0 n].

Lemma shrincs_slh_chain_step pp a i x s n :
  s < slh_chain_base ->
  shrincs_slh_chain shrincs_slh_table pp a i x s n.+1 =
  shrincs_slh_chain shrincs_slh_table pp a i
    (shrincs_slh_sha256_hash pp (shrincs_slh_wots_hash_address a i s) [:: x])
    s.+1 n.
Proof.
move=> hs.
rewrite /shrincs_slh_chain chainc_shift FcE //.
Qed.

Lemma kprog_chain a i s n x :
  s + n <= slh_chain_base ->
  kprog cls p (chain_prog a i s n x)
    (fun pp => shrincs_slh_chain shrincs_slh_table pp a i x s n)
    (fun pp => chain_trace pp a i s n x).
Proof.
elim: n s x => [|n ih] s x hsn.
- apply: kprog_conv (kprog_ret cls p x).
  + by [].
  + by [].
- have hs : s < slh_chain_base.
  { by apply: leq_trans _ hsn; rewrite addnS ltnS leq_addr. }
  have hn : s.+1 + n <= slh_chain_base by rewrite addSnnS.
  have h1 := kprog_hcall (shrincs_slh_wots_hash_address a i s) [:: x] erefl.
  have hbind := @kprog_bind cls p _ _
    (hcall cls (shrincs_slh_wots_hash_address a i s) [:: x])
    (fun y => chain_prog a i s.+1 n y)
    (fun pp => shrincs_slh_sha256_hash pp (shrincs_slh_wots_hash_address a i s) [:: x])
    (fun _ => [:: hcall_trace (shrincs_slh_wots_hash_address a i s) [:: x]])
    (fun y pp => shrincs_slh_chain shrincs_slh_table pp a i y s.+1 n)
    (fun y pp => chain_trace pp a i s.+1 n y) h1 (fun y => ih s.+1 y hn).
  apply: kprog_conv hbind.
  + by move=> pp; exact: esym (shrincs_slh_chain_step pp a i x s n hs).
  + move=> pp.
    rewrite /chain_trace.
    have e : iota 0 n.+1 = 0 :: map (addn 1) (iota 0 n) by rewrite -iotaDl.
    rewrite e /= -map_comp.
    congr (_ :: _); first by rewrite addn0.
    apply: eq_map => j /=.
    by rewrite (FcE (bytes 16) (bytes 16) slh_chain_base _ pp i s x hs) add0n add1n addnS.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The ends and the public key of one WOTS-TW key *)

Definition wots_secret (keys : shrincs_slh_secret_table)
    (a : shrincs_slh_coord) (i : nat) : bytes 16 :=
  odflt (zeros 16) (getm keys (shrincs_slh_wots_prf_address a i)).

Definition ends_prog (a : shrincs_slh_coord) (keys : shrincs_slh_secret_table) :
    raw_code (chList (bytes 16)) :=
  mapM (fun i => chain_prog a i 0 slh_chain_base.-1 (wots_secret keys a i))
    (iota 0 slh_chain_count).

Definition ends_val pp a keys : seq (bytes 16) :=
  [seq shrincs_slh_chain shrincs_slh_table pp a i (wots_secret keys a i) 0
    slh_chain_base.-1 | i <- iota 0 slh_chain_count].

Definition ends_trace pp a keys : seq tcr_call :=
  flatten [seq chain_trace pp a i 0 slh_chain_base.-1 (wots_secret keys a i)
    | i <- iota 0 slh_chain_count].

Lemma kprog_ends a keys :
  kprog cls p (ends_prog a keys) (fun pp => ends_val pp a keys)
    (fun pp => ends_trace pp a keys).
Proof.
exact: (kprog_mapM cls p (fun i => chain_prog a i 0 slh_chain_base.-1 (wots_secret keys a i))
  (fun i pp => shrincs_slh_chain shrincs_slh_table pp a i (wots_secret keys a i) 0
    slh_chain_base.-1)
  (fun i pp => chain_trace pp a i 0 slh_chain_base.-1 (wots_secret keys a i))
  (iota 0 slh_chain_count)
  (fun i => kprog_chain a i 0 slh_chain_base.-1 (wots_secret keys a i)
    (leq_trans (leqnn _) (leq_pred _)))).
Qed.

Definition leaf_prog (a : shrincs_slh_coord) (keys : shrincs_slh_secret_table) :
    raw_code (bytes 16) :=
  ends ← ends_prog a keys ;;
  hcall cls (shrincs_slh_wots_pk_address a) ends.

Definition leaf_val pp a keys : bytes 16 :=
  shrincs_slh_sha256_hash pp (shrincs_slh_wots_pk_address a) (ends_val pp a keys).

Definition leaf_trace pp a keys : seq tcr_call :=
  ends_trace pp a keys ++
  [:: hcall_trace (shrincs_slh_wots_pk_address a) (ends_val pp a keys)].

Lemma kprog_leaf a keys :
  kprog cls p (leaf_prog a keys) (fun pp => leaf_val pp a keys)
    (fun pp => leaf_trace pp a keys).
Proof.
rewrite /leaf_prog.
exact: (@kprog_bind cls p _ _ (ends_prog a keys)
  (fun ends => hcall cls (shrincs_slh_wots_pk_address a) ends)
  (fun pp => ends_val pp a keys) (fun pp => ends_trace pp a keys)
  (fun ends pp => shrincs_slh_sha256_hash pp (shrincs_slh_wots_pk_address a) ends)
  (fun ends pp => [:: hcall_trace (shrincs_slh_wots_pk_address a) ends])
  (kprog_ends a keys)
  (fun ends => kprog_hcall (shrincs_slh_wots_pk_address a) ends erefl)).
Qed.

End Universe.

(* ------------------------------------------------------------------ *)
(** ** All keys of the virtual hypertree *)

Section Keys.
Context (cls : tweak -> bool) (p : nat).

Definition leaves_prog (keys : shrincs_slh_secret_table) : raw_code 'unit :=
  _ ← mapM (fun a => leaf_prog cls a keys) slh_wots_keys ;;
  ret tt.

Definition leaves_trace pp keys : seq tcr_call :=
  flatten [seq leaf_trace pp a keys | a <- slh_wots_keys].

Lemma kprog_leaves keys :
  kprog cls p (leaves_prog keys) (fun _ => tt) (fun pp => leaves_trace pp keys).
Proof.
rewrite /leaves_prog.
have hm := kprog_mapM cls p (fun a => leaf_prog cls a keys)
  (fun a pp => leaf_val pp a keys) (fun a pp => leaf_trace pp a keys)
  slh_wots_keys (fun a => kprog_leaf cls p a keys).
have hb := @kprog_bind cls p _ _ _ (fun _ => ret tt) _ _ (fun _ _ => tt)
  (fun _ _ => [::]) hm (fun _ => kprog_ret cls p tt).
apply: kprog_conv hb.
- by [].
- by move=> pp; rewrite /leaves_trace cats0.
Qed.

End Keys.

(* ------------------------------------------------------------------ *)
(** ** The chain class of the universe *)

Lemma class_calls_flatten cls (ls : seq (seq tcr_call)) :
  class_calls cls (flatten ls) = flatten [seq class_calls cls l | l <- ls].
Proof.
elim: ls => [|l ls ih] //=.
by rewrite /class_calls filter_cat -/(class_calls cls l) -/(class_calls cls (flatten ls)) ih.
Qed.

Lemma chain_trace_class pp a i s n x :
  all (fun c => slh_wots_hash_class c.1) (chain_trace pp a i s n x).
Proof.
by apply/allP => c /mapP [j _ ->].
Qed.

Lemma ends_trace_class pp a keys :
  all (fun c => slh_wots_hash_class c.1) (ends_trace pp a keys).
Proof.
rewrite /ends_trace.
apply/allP => c /flattenP [l /mapP [i _ ->] hc].
exact: (allP (chain_trace_class pp a i 0 slh_chain_base.-1 (wots_secret keys a i)) c hc).
Qed.

Lemma leaf_trace_chain_class pp a keys :
  class_calls slh_wots_hash_class (leaf_trace pp a keys) = ends_trace pp a keys.
Proof.
rewrite /leaf_trace /class_calls filter_cat.
have -> : [seq c <- ends_trace pp a keys | slh_wots_hash_class c.1] = ends_trace pp a keys.
{ exact: all_filterP (ends_trace_class pp a keys). }
by [].
Qed.

Lemma flatten_map_ext {A B : Type} (f g : A -> seq B) (xs : seq A) :
  (forall x, f x = g x) -> flatten (map f xs) = flatten (map g xs).
Proof. by move=> h; congr flatten; apply: eq_map. Qed.

Lemma leaves_trace_chain_class pp keys :
  class_calls slh_wots_hash_class (leaves_trace pp keys) =
  flatten [seq ends_trace pp a keys | a <- slh_wots_keys].
Proof.
rewrite /leaves_trace class_calls_flatten -map_comp.
apply: flatten_map_ext => a.
exact: leaf_trace_chain_class.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Word ranges of the virtual keys *)

Lemma slh_layer_trees_le l : slh_layer_trees l <= 2 ^ 36.
Proof.
rewrite /slh_layer_trees.
apply: leq_trans (leq_pexp2l (isT : 0 < 2) (_ : slh_xmss_height *
  (slh_layer_count - l - 1) <= 36)) _; last exact: leqnn.
have h4 : slh_layer_count - l - 1 <= 4.
{ rewrite subnAC.
  exact: leq_subr. }
exact: leq_trans (leq_mul (leqnn slh_xmss_height) h4) (leqnn 36).
Qed.

Lemma wf_range (ws : jasmin_wsize.wsize) count i :
  (Z.of_nat count <= wbase ws)%Z -> i < count -> (Z.of_nat i < wbase ws)%Z.
Proof.
move=> hc /ltP /Znat.Nat2Z.inj_lt hi.
exact: Z.lt_le_trans hi hc.
Qed.

Lemma slh_wots_keys_wf a : a \in slh_wots_keys -> slh_coord_wf a.
Proof.
move=> ha.
have [hl ht hk] := slh_wots_keys_range a ha.
split.
- apply: (wf_range U8 slh_layer_count a.1.1 _ hl).
  by apply/Z.leb_le.
- split.
  + apply: (wf_range U64 (2 ^ 36) a.1.2 _ (leq_trans ht (slh_layer_trees_le a.1.1))).
    rewrite Z_of_nat_expn2.
    by apply/Z.leb_le.
  + apply: (wf_range U32 (2 ^ slh_xmss_height) a.2 _ hk).
    rewrite Z_of_nat_expn2.
    by apply/Z.leb_le.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Tweaks of the chain calls *)

Definition wots_tweaks (a : shrincs_slh_coord) : seq tweak :=
  flatten [seq [seq slh_wots_hash_tweak a i (0 + j) | j <- iota 0 slh_chain_base.-1]
    | i <- iota 0 slh_chain_count].

Lemma unzip1_chain_trace pp a i s n x :
  unzip1 (chain_trace pp a i s n x) =
  [seq slh_wots_hash_tweak a i (s + j) | j <- iota 0 n].
Proof.
by rewrite /chain_trace /unzip1 -map_comp.
Qed.

Lemma unzip1_ends_trace pp a keys :
  unzip1 (ends_trace pp a keys) = wots_tweaks a.
Proof.
rewrite /ends_trace /wots_tweaks /unzip1 map_flatten -map_comp.
apply: flatten_map_ext => i.
exact: (unzip1_chain_trace pp a i 0 slh_chain_base.-1 (wots_secret keys a i)).
Qed.

Lemma wbase32_small i : i < 256 -> (Z.of_nat i < wbase U32)%Z.
Proof.
move=> hi.
apply: (wf_range U32 256 i _ hi).
by apply/Z.leb_le.
Qed.

Lemma slh_chain_count_lt : slh_chain_count < 256.
Proof. by []. Qed.

Lemma slh_chain_step_lt : slh_chain_base.-1 < 256.
Proof. by []. Qed.

Lemma wots_tweak_inj a a' i i' j j' :
  slh_coord_wf a -> slh_coord_wf a' ->
  i < 256 -> i' < 256 -> j < 256 -> j' < 256 ->
  slh_wots_hash_tweak a i j = slh_wots_hash_tweak a' i' j' ->
  [/\ a = a', i = i' & j = j'].
Proof.
move=> hw hw' hi hi' hj hj' he.
have := slh_wots_hash_tweak_inj a a' i i' j j' hw hw' (wbase32_small _ hi) (wbase32_small _ hi')
  (wbase32_small _ hj) (wbase32_small _ hj') he.
by case=> -> -> ->.
Qed.

Arguments wots_tweak_inj {a a' i i' j j'} _ _ _ _ _ _ _.

Lemma wots_tweaks_mem a e :
  e \in wots_tweaks a ->
  exists i j, [/\ i < slh_chain_count, j < slh_chain_base.-1 &
    e = slh_wots_hash_tweak a i j].
Proof.
rewrite /wots_tweaks => /flatten_mapP [i hi /mapP [j hj ->]].
move: hi; rewrite mem_iota add0n => /andP [_ hi'].
move: hj; rewrite mem_iota add0n => /andP [_ hj'].
exists i, j.
by split; rewrite ?add0n.
Qed.

Lemma wots_tweaks_uniq a : slh_coord_wf a -> uniq (wots_tweaks a).
Proof.
move=> hw.
rewrite /wots_tweaks.
apply: (uniq_flatten_map _ _ (iota_uniq 0 slh_chain_count)).
- move=> i hi.
  rewrite map_inj_in_uniq; last exact: iota_uniq.
  move=> j j' hj hj' he.
  have hi' : i < 256.
  { move: hi; rewrite mem_iota add0n => /andP [_ h].
    exact: ltn_trans h slh_chain_count_lt. }
  have hjj : forall k, k \in iota 0 slh_chain_base.-1 -> k < 256.
  { move=> k hk.
    move: hk; rewrite mem_iota add0n => /andP [_ h].
    exact: ltn_trans h slh_chain_step_lt. }
  have [_ _ hjj'] := wots_tweak_inj hw hw hi' hi' (hjj _ hj) (hjj _ hj') he.
  exact: hjj'.
- move=> i i' e hi hi' he he'.
  move/mapP: he => [j hj ej].
  move/mapP: he' => [j' hj' ej'].
  have hb : forall k, k \in iota 0 slh_chain_count -> k < 256.
  { move=> k hk.
    move: hk; rewrite mem_iota add0n => /andP [_ h].
    exact: ltn_trans h slh_chain_count_lt. }
  have hc : forall k, k \in iota 0 slh_chain_base.-1 -> k < 256.
  { move=> k hk.
    move: hk; rewrite mem_iota add0n => /andP [_ h].
    exact: ltn_trans h slh_chain_step_lt. }
  have hjj := hc _ hj.
  have hjj' := hc _ hj'.
  have heq : slh_wots_hash_tweak a i (0 + j) = slh_wots_hash_tweak a i' (0 + j')
    by rewrite -ej -ej'.
  have [_ hii _] := wots_tweak_inj hw hw (hb _ hi) (hb _ hi') hjj hjj' heq.
  exact: hii.
Qed.

Lemma wots_tweaks_disjoint a a' e :
  slh_coord_wf a -> slh_coord_wf a' ->
  e \in wots_tweaks a -> e \in wots_tweaks a' -> a = a'.
Proof.
move=> hw hw' he he'.
have [i [j [hi hj ei]]] := wots_tweaks_mem a e he.
have [i' [j' [hi' hj' ei']]] := wots_tweaks_mem a' e he'.
have hb : forall k, k < slh_chain_count -> k < 256.
{ move=> k h.
  exact: ltn_trans h slh_chain_count_lt. }
have hc : forall k, k < slh_chain_base.-1 -> k < 256.
{ move=> k h.
  exact: ltn_trans h slh_chain_step_lt. }
have heq : slh_wots_hash_tweak a i j = slh_wots_hash_tweak a' i' j' by rewrite -ei -ei'.
have [haa _ _] := wots_tweak_inj hw hw' (hb _ hi) (hb _ hi') (hc _ hj) (hc _ hj') heq.
exact: haa.
Qed.

Lemma size_flatten_const {A : eqType} {B : Type} (f : A -> seq B) (s : seq A) c :
  (forall x, x \in s -> size (f x) = c) ->
  size (flatten (map f s)) = size s * c.
Proof.
elim: s => [|x s ih] hf //=.
have hx : size (f x) = c by apply: hf; rewrite inE eqxx.
have hs : forall y, y \in s -> size (f y) = c.
{ move=> y hy; apply: hf; by rewrite inE hy orbT. }
by rewrite size_cat hx (ih hs) mulSn.
Qed.

Lemma size_chain_trace pp a i s n x : size (chain_trace pp a i s n x) = n.
Proof. by rewrite /chain_trace size_map size_iota. Qed.

Lemma size_ends_trace pp a keys :
  size (ends_trace pp a keys) = slh_chain_count * slh_chain_base.-1.
Proof.
rewrite /ends_trace.
rewrite (size_flatten_const _ _ slh_chain_base.-1).
- by move=> i _; rewrite size_chain_trace.
- by rewrite size_iota.
Qed.

Lemma chain_targets_size pp keys :
  size (class_calls slh_wots_hash_class (leaves_trace pp keys)) =
  slh_wots_count * (slh_chain_count * slh_chain_base.-1).
Proof.
rewrite leaves_trace_chain_class.
rewrite (size_flatten_const _ _ (slh_chain_count * slh_chain_base.-1)).
- by move=> a _; rewrite size_ends_trace.
- by rewrite slh_wots_keys_size.
Qed.

Lemma chain_targets_uniq pp keys :
  uniq (unzip1 (class_calls slh_wots_hash_class (leaves_trace pp keys))).
Proof.
rewrite leaves_trace_chain_class /unzip1 map_flatten -map_comp.
apply: (uniq_flatten_map _ _ slh_wots_keys_uniq).
- move=> a ha.
  rewrite /comp.
  have -> : [seq c.1 | c <- ends_trace pp a keys] = wots_tweaks a
    by exact: unzip1_ends_trace.
  exact: wots_tweaks_uniq (slh_wots_keys_wf a ha).
- move=> a a' e ha ha' he he'.
  rewrite /comp in he he'.
  have e1 : [seq c.1 | c <- ends_trace pp a keys] = wots_tweaks a
    by exact: unzip1_ends_trace.
  have e2 : [seq c.1 | c <- ends_trace pp a' keys] = wots_tweaks a'
    by exact: unzip1_ends_trace.
  rewrite e1 in he; rewrite e2 in he'.
  exact: wots_tweaks_disjoint (slh_wots_keys_wf a ha) (slh_wots_keys_wf a' ha') he he'.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Honest chain calls are targets *)

Lemma chain_call_mem pp keys l t k i j :
  l < slh_layer_count -> t < slh_layer_trees l -> k < 2 ^ slh_xmss_height ->
  i < slh_chain_count -> j < slh_chain_base.-1 ->
  hcall_trace (shrincs_slh_wots_hash_address (l, t, k) i j)
    [:: shrincs_slh_chain shrincs_slh_table pp (l, t, k) i
      (wots_secret keys (l, t, k) i) 0 j]
  \in class_calls slh_wots_hash_class (leaves_trace pp keys).
Proof.
move=> hl ht hk hi hj.
rewrite leaves_trace_chain_class.
apply/flatten_mapP; exists (l, t, k).
- exact: slh_wots_keys_in.
- rewrite /ends_trace.
  apply/flatten_mapP; exists i.
  + by rewrite mem_iota add0n leq0n hi.
  + rewrite /chain_trace.
    apply/mapP; exists j.
    * by rewrite mem_iota add0n leq0n hj.
    * by rewrite add0n.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Validity of the programs *)

Section Valid.
Context (cls : tweak -> bool) (L : Locations).

Lemma route_call_valid t m :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (route_call cls t m).
Proof.
rewrite /route_call.
case: (cls t).
- eapply valid_opr; [by rewrite /tcr_query_op; fmap_solve | move=> y; exact: valid_ret].
- eapply valid_opr; [by rewrite /tcr_eval_op; fmap_solve | move=> y; exact: valid_ret].
Qed.

Lemma hcall_valid ad nodes :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (hcall cls ad nodes).
Proof. exact: route_call_valid. Qed.

Lemma chain_prog_valid a i s n x :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (chain_prog cls a i s n x).
Proof.
elim: n s x => [|n ih] s x /=.
- exact: valid_ret.
- eapply valid_bind; first exact: hcall_valid.
  move=> y; exact: ih.
Qed.

Lemma mapM_valid {A : Type} {B : choice_type} (f : A -> raw_code B) (xs : seq A) :
  (forall x, ValidCode L (smtcr.I_SMTCR shrincs_thf) (f x)) ->
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (mapM f xs).
Proof.
move=> hf.
elim: xs => [|x xs ih] /=; first exact: valid_ret.
eapply valid_bind; first exact: hf.
move=> y; eapply valid_bind; first exact: ih.
move=> ys; exact: valid_ret.
Qed.

Lemma leaves_prog_valid keys :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (leaves_prog cls keys).
Proof.
rewrite /leaves_prog.
eapply valid_bind.
- apply: mapM_valid => a.
  rewrite /leaf_prog /ends_prog.
  eapply valid_bind.
  + apply: mapM_valid => i; exact: chain_prog_valid.
  + move=> ends; exact: hcall_valid.
- move=> _; exact: valid_ret.
Qed.

End Valid.
