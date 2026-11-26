(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.puniverse

    The pre-reveal universe of the world [P]: the digit-dependent targets of
    the chain collision hop, committed layer by layer through the answers of
    the collision game. *)

From mathcomp Require Import word_ssrZ word reals.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.
From Shrincs.internal.ssprove.lib Require Import prelude chain.core
  toolkit.relational_rules toolkit.denotational_rules toolkit.sample_seq.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address model.wots
  model.xmss model.fors model.hypertree bridge.model
  bridge.table games wots.classes wots.schedule wots.universe
  sampling.tcr_service sampling.kprog sampling.filter ud.model ud.games
  ud.tables ud.static ud.core ud.disjoint ud.addr_facts ud.loop ud.final ud.pre
  ud.ptcr fors.leaf_hop fors.universe.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

(** The blocks of equal length of a flattened list. *)
Lemma nth_flatten_blocks (A B : Type) (d : B) (a0 : A) (f : A -> seq B)
    (l : seq A) (N : nat) p r :
  (forall x, size (f x) = N) -> p < size l -> r < N ->
  nth d (flatten [seq f x | x <- l]) (p * N + r) = nth d (f (nth a0 l p)) r.
Proof.
move=> hf.
elim: l p => [|x l ih] [|p] //= hp hr.
- by rewrite mul0n add0n nth_cat hf hr.
- rewrite nth_cat hf.
  have -> : (p.+1 * N + r < N) = false.
  { by rewrite mulSn -addnA; apply/negbTE; rewrite -leqNgt leq_addr. }
  have -> : p.+1 * N + r - N = p * N + r.
  { by rewrite mulSn -addnA addKn. }
  exact: ih.
Qed.

Arguments nth_flatten_blocks {A B} d a0 f l N p r _ _ _.

Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  sample_seq keys_stack dBytes ud_root ud_lookup.

Definition ud_fidx (ai : shrincs_slh_coord * nat) (n : nat) : nat :=
  n * size ud_chains + index ai ud_chains.

Lemma idx_lt (N I n F : nat) : I < N -> n < F -> n * N + I < N * F.
Proof.
move=> hi hn.
have h1 : n * N + I < n * N + N by rewrite ltn_add2l.
have h2 : n * N + N = n.+1 * N by rewrite mulSn addnC.
have h3 : n.+1 * N <= F * N := leq_mul hn (leqnn _).
rewrite [N * F]mulnC.
exact: (@ltn_leq_trans _ _ _ h1 (leq_trans (eq_leq h2) h3)).
Qed.

Lemma ud_fidx_lt ai n :
  ai \in ud_chains -> n < ud_fpos -> ud_fidx ai n < ud_fcap.
Proof.
move=> hai hn.
have hi : index ai ud_chains < size ud_chains by rewrite index_mem.
exact: (idx_lt _ _ _ _ hi hn).
Qed.

Local Transparent ud_block.
Lemma ud_nth_schedule ai n :
  ai \in ud_chains -> n < ud_fpos ->
  ud_fa (ud_fidx ai n) = ud_address ai.1 ai.2 n.+1.
Proof.
move=> hai hn.
rewrite /ud_fa ud_schedule_pos_form /ud_fidx.
rewrite (nth_flatten_blocks (ud_address (0, 0, 0) 0 0) 0 (fun p => ud_block p.+1)
  (iota 0 ud_fpos) (size ud_chains) n (index ai ud_chains)).
- by move=> x; exact: size_ud_block.
- by rewrite size_iota.
- by rewrite index_mem.
- rewrite nth_iota // add0n /ud_block.
  rewrite (nth_map ai) ?index_mem //.
  by rewrite nth_index.
Qed.
Local Opaque ud_block.

Lemma ud_nth_tweak ai n :
  ai \in ud_chains -> n < ud_fpos ->
  ud_ft (ud_fidx ai n) = slh_wots_hash_tweak ai.1 ai.2 n.
Proof.
move=> hai hn.
rewrite /ud_ft /ud_ftweaks /ud_fidx.
rewrite (nth_flatten_blocks (slh_wots_pk_tweak (0, 0, 0)) 0
  (fun p => [seq slh_wots_hash_tweak b.1 b.2 p | b <- ud_chains])
  (iota 0 ud_fpos) (size ud_chains) n (index ai ud_chains)).
- by move=> x; rewrite size_map.
- by rewrite size_iota.
- by rewrite index_mem.
- rewrite nth_iota // add0n.
  rewrite (nth_map ai) ?index_mem //.
  by rewrite nth_index.
Qed.

(** The override entry of chain [ai] at position [n+1] is the hash of the
    hidden value at the same index. *)
Lemma ud_fkeys_entry pp (xs : seq (bytes 16)) keys0 (x0 : bytes 16) ai n :
  size xs = ud_fcap -> ai \in ud_chains -> n < ud_fpos ->
  getm (ud_fkeys true pp xs keys0) (ud_address ai.1 ai.2 n.+1) =
  Some (Th pp (slh_wots_hash_tweak ai.1 ai.2 n) (nth x0 xs (ud_fidx ai n))).
Proof.
move=> hsz hai hn.
have hj := ud_fidx_lt ai n hai hn.
have hja : ud_fidx ai n < size (slh_ud_schedule ud_fpos) :=
  eq_ind_r (fun m => ud_fidx ai n < m) hj size_ud_schedule_fpos.
have hjt : ud_fidx ai n < size ud_ftweaks :=
  eq_ind_r (fun m => ud_fidx ai n < m) hj size_ud_ftweaks.
have hq : size (ud_answers true pp ud_fqueries xs) = size (slh_ud_schedule ud_fpos) :=
  etrans (size_ud_answers true pp ud_fqueries xs (etrans hsz (esym size_fqueries)))
    (etrans size_fqueries (esym size_ud_schedule_fpos)).
have hn1 := getm_stack_nth (slh_ud_schedule ud_fpos)
  (ud_answers true pp ud_fqueries xs) keys0 (ud_address (0, 0, 0) 0 0) x0
  (ud_fidx ai n) (ud_schedule_uniq ud_fpos) hq hja.
have hn2 := nth_ud_answers pp ud_ftweaks xs (slh_wots_pk_tweak (0, 0, 0)) x0 x0
  (ud_fidx ai n) (etrans hsz (esym size_ud_ftweaks)) hjt.
rewrite -(ud_nth_schedule ai n hai hn) -(ud_nth_tweak ai n hai hn).
rewrite /ud_fkeys /ud_fans /ud_fa.
rewrite hn1 /ud_ft.
by rewrite /ud_fqueries hn2.
Qed.

(* ------------------------------------------------------------------ *)
(** ** One chain of the world [P] *)

Section PUniverse.
Context (cls : tweak -> bool) (p : nat).

(** The chain of digit [d] starts at the override entry [Th (x)] of position
    [d] (or at the secret for [d = 0]) and then follows the honest hashes. *)
Definition pchain_start (pp : bytes 16) a i d (sec x : bytes 16) : bytes 16 :=
  if d == 0 then sec else Th pp (slh_wots_hash_tweak a i d.-1) x.

Definition pchain_prog (a : shrincs_slh_coord) (i d : nat) (sec x : bytes 16) :
    raw_code (bytes 16) :=
  if d == 0 then chain_prog cls a i 0 slh_chain_base.-1 sec
  else
    y ← route_call cls (slh_wots_hash_tweak a i d.-1) (tval x) ;;
    chain_prog cls a i d (slh_chain_base.-1 - d) y.

Definition pchain_val pp a i d (sec x : bytes 16) : bytes 16 :=
  shrincs_slh_chain shrincs_slh_table pp a i (pchain_start pp a i d sec x) d
    (slh_chain_base.-1 - d).

Definition pchain_trace pp a i d (sec x : bytes 16) : seq tcr_call :=
  (if d == 0 then [::] else [:: (slh_wots_hash_tweak a i d.-1, tval x)]) ++
  chain_trace pp a i d (slh_chain_base.-1 - d) (pchain_start pp a i d sec x).

Lemma kprog_pchain a i d sec x :
  d < slh_chain_base ->
  kprog cls p (pchain_prog a i d sec x) (fun pp => pchain_val pp a i d sec x)
    (fun pp => pchain_trace pp a i d sec x).
Proof.
move=> hd.
rewrite /pchain_prog.
case h0: (d == 0).
- have e : d = 0 := eqP h0.
  subst d.
  apply: kprog_conv (kprog_chain cls p a i 0 slh_chain_base.-1 sec
    (leq_trans (leqnn _) (leq_pred _))).
  + by move=> pp; rewrite /pchain_val /pchain_start /= ?subn0.
  + by move=> pp; rewrite /pchain_trace /pchain_start /= ?subn0.
- have hd' : d <= slh_chain_base.-1 by rewrite -ltnS prednK.
  have hs : d + (slh_chain_base.-1 - d) <= slh_chain_base.
  { by rewrite (subnKC hd'); exact: leq_pred. }
  have hb := @kprog_bind cls p _ _
    (route_call cls (slh_wots_hash_tweak a i d.-1) (tval x))
    (fun y => chain_prog cls a i d (slh_chain_base.-1 - d) y)
    (fun pp => Th pp (slh_wots_hash_tweak a i d.-1) (tval x))
    (fun _ => [:: (slh_wots_hash_tweak a i d.-1, tval x)])
    (fun y pp => shrincs_slh_chain shrincs_slh_table pp a i y d
      (slh_chain_base.-1 - d))
    (fun y pp => chain_trace pp a i d (slh_chain_base.-1 - d) y)
    (kprog_route cls p _ _)
    (fun y => kprog_chain cls p a i d (slh_chain_base.-1 - d) y hs).
  apply: kprog_conv hb.
  + by move=> pp; rewrite /pchain_val /pchain_start h0.
  + by move=> pp; rewrite /pchain_trace /pchain_start h0.
Qed.

Lemma ud_digit_lt m i : ud_digit m i < slh_chain_base.
Proof.
rewrite /ud_digit.
case: (insub i) => [j|] /=; last by [].
exact: ltn_ord.
Qed.

Definition pxval (xs : seq (bytes 16)) a i d : bytes 16 :=
  nth (zeros 16) xs (ud_fidx (a, i) d.-1).

Definition pends_prog (a : shrincs_slh_coord) (m : bytes 16)
    (xs : seq (bytes 16)) (keys0 : shrincs_slh_secret_table) :
    raw_code (chList (bytes 16)) :=
  mapM (fun i => pchain_prog a i (ud_digit m i) (ud_secret keys0 a i)
    (pxval xs a i (ud_digit m i))) (iota 0 slh_chain_count).

Definition pends_val pp a m xs keys0 : seq (bytes 16) :=
  [seq pchain_val pp a i (ud_digit m i) (ud_secret keys0 a i)
    (pxval xs a i (ud_digit m i)) | i <- iota 0 slh_chain_count].

Definition pends_trace pp a m xs keys0 : seq tcr_call :=
  flatten [seq pchain_trace pp a i (ud_digit m i) (ud_secret keys0 a i)
    (pxval xs a i (ud_digit m i)) | i <- iota 0 slh_chain_count].

Lemma kprog_pends a m xs keys0 :
  kprog cls p (pends_prog a m xs keys0) (fun pp => pends_val pp a m xs keys0)
    (fun pp => pends_trace pp a m xs keys0).
Proof.
exact: (kprog_mapM cls p
  (fun i => pchain_prog a i (ud_digit m i) (ud_secret keys0 a i)
    (pxval xs a i (ud_digit m i)))
  (fun i pp => pchain_val pp a i (ud_digit m i) (ud_secret keys0 a i)
    (pxval xs a i (ud_digit m i)))
  (fun i pp => pchain_trace pp a i (ud_digit m i) (ud_secret keys0 a i)
    (pxval xs a i (ud_digit m i)))
  (iota 0 slh_chain_count)
  (fun i => kprog_pchain a i (ud_digit m i) _ _ (ud_digit_lt m i))).
Qed.

Definition pleaf_prog a m xs keys0 : raw_code (bytes 16) :=
  ends ← pends_prog a m xs keys0 ;;
  hcall cls (shrincs_slh_wots_pk_address a) ends.

Definition pleaf_val pp a m xs keys0 : bytes 16 :=
  shrincs_slh_sha256_hash pp (shrincs_slh_wots_pk_address a)
    (pends_val pp a m xs keys0).

Definition pleaf_trace pp a m xs keys0 : seq tcr_call :=
  pends_trace pp a m xs keys0 ++
  [:: hcall_trace (shrincs_slh_wots_pk_address a) (pends_val pp a m xs keys0)].

Lemma kprog_pleaf a m xs keys0 :
  kprog cls p (pleaf_prog a m xs keys0) (fun pp => pleaf_val pp a m xs keys0)
    (fun pp => pleaf_trace pp a m xs keys0).
Proof.
rewrite /pleaf_prog.
exact: (@kprog_bind cls p _ _ (pends_prog a m xs keys0)
  (fun ends => hcall cls (shrincs_slh_wots_pk_address a) ends)
  (fun pp => pends_val pp a m xs keys0) (fun pp => pends_trace pp a m xs keys0)
  (fun ends pp => shrincs_slh_sha256_hash pp (shrincs_slh_wots_pk_address a) ends)
  (fun ends pp => [:: hcall_trace (shrincs_slh_wots_pk_address a) ends])
  (kprog_pends a m xs keys0)
  (fun ends => kprog_hcall cls p (shrincs_slh_wots_pk_address a) ends erefl)).
Qed.

End PUniverse.

(* ------------------------------------------------------------------ *)
(** ** The programs compute the hybrid model values *)

Lemma ud_fkeys_prf pp xs keys0 (a : shrincs_slh_coord) i :
  getm (ud_fkeys true pp xs keys0) (shrincs_slh_wots_prf_address a i) =
  getm keys0 (shrincs_slh_wots_prf_address a i).
Proof.
rewrite /ud_fkeys.
apply: getm_stack_out.
apply/negP => hin.
have [n hb] := ud_schedule_in_block _ _ hin.
by move: (prf_notin_block n a i); rewrite hb.
Qed.

Lemma ud_secret_fkeys pp xs keys0 a i :
  ud_secret (ud_fkeys true pp xs keys0) a i = ud_secret keys0 a i.
Proof. by rewrite /ud_secret ud_fkeys_prf. Qed.

Local Transparent ud_lookup.
Lemma ud_chain_val pp xs keys0 a i d :
  size xs = ud_fcap -> (a, i) \in ud_chains -> d < slh_chain_base ->
  ud_chain_node ud_fpos (ud_lookup (ud_fkeys true pp xs keys0)) pp a i d
    (ud_secret keys0 a i) slh_chain_base.-1 =
  pchain_val pp a i d (ud_secret keys0 a i) (pxval xs a i d).
Proof.
move=> hsz hai hd.
have hd' : d <= ud_fpos by rewrite /ud_fpos -ltnS; exact: hd.
rewrite /ud_chain_node /ud_chain_root (elimT minn_idPr hd') /pchain_val /pchain_start.
case h0: (d == 0).
- by rewrite (eqP h0).
- have hpos : 0 < d by rewrite lt0n h0.
  have hd1 : d.-1 < ud_fpos :=
    eq_ind_r (fun k => k <= ud_fpos) hd' (prednK hpos).
  have ent := ud_fkeys_entry pp xs keys0 (zeros 16) (a, i) d.-1 hsz hai hd1.
  rewrite (prednK hpos) in ent.
  by rewrite /ud_lookup ent /= /pxval.
Qed.
Local Opaque ud_lookup.

(* ------------------------------------------------------------------ *)
(** ** The layered messages and trees *)

Section PTree.
Context (cls : tweak -> bool) (p : nat) (xs : seq (bytes 16))
  (keys0 : shrincs_slh_secret_table).
Context (msg0p : nat -> raw_code (bytes 16))
  (vm0 : nat -> bytes 16 -> bytes 16) (tr0 : nat -> bytes 16 -> seq tcr_call)
  (hm0 : forall idx, kprog cls p (msg0p idx) (vm0 idx) (tr0 idx)).

Fixpoint pxnode_prog (l : nat) (msgp : nat -> raw_code (bytes 16)) (t h : nat) :
    nat -> raw_code (bytes 16) :=
  match h with
  | 0 => fun q =>
      m ← msgp (addn (muln t (expn 2 slh_xmss_height)) q) ;;
      pleaf_prog cls (l, t, q) m xs keys0
  | h'.+1 => fun q =>
      a ← pxnode_prog l msgp t h' q.*2 ;;
      b ← pxnode_prog l msgp t h' q.*2.+1 ;;
      hcall cls (shrincs_slh_xmss_address (l, t, 0) h'.+1 q) [:: a; b]
  end.

Fixpoint pxnode_val (pp : bytes 16) (l : nat) (msgv : nat -> bytes 16) (t h : nat) :
    nat -> bytes 16 :=
  match h with
  | 0 => fun q =>
      pleaf_val pp (l, t, q) (msgv (addn (muln t (expn 2 slh_xmss_height)) q)) xs keys0
  | h'.+1 => fun q =>
      shrincs_slh_sha256_hash pp (shrincs_slh_xmss_address (l, t, 0) h'.+1 q)
        [:: pxnode_val pp l msgv t h' q.*2; pxnode_val pp l msgv t h' q.*2.+1]
  end.

Fixpoint pxnode_trace (pp : bytes 16) (l : nat) (msgv : nat -> bytes 16)
    (trm : nat -> seq tcr_call) (t h : nat) : nat -> seq tcr_call :=
  match h with
  | 0 => fun q =>
      trm (addn (muln t (expn 2 slh_xmss_height)) q) ++
      pleaf_trace pp (l, t, q) (msgv (addn (muln t (expn 2 slh_xmss_height)) q)) xs keys0
  | h'.+1 => fun q =>
      pxnode_trace pp l msgv trm t h' q.*2 ++
      pxnode_trace pp l msgv trm t h' q.*2.+1 ++
      [:: hcall_trace (shrincs_slh_xmss_address (l, t, 0) h'.+1 q)
            [:: pxnode_val pp l msgv t h' q.*2; pxnode_val pp l msgv t h' q.*2.+1]]
  end.

Lemma kprog_pxnode l msgp (vmsg : nat -> bytes 16 -> bytes 16)
    (trmsg : nat -> bytes 16 -> seq tcr_call) t h :
  (forall idx, kprog cls p (msgp idx) (vmsg idx) (trmsg idx)) ->
  forall q,
  kprog cls p (pxnode_prog l msgp t h q)
    (fun pp => pxnode_val pp l (fun idx => vmsg idx pp) t h q)
    (fun pp => pxnode_trace pp l (fun idx => vmsg idx pp)
      (fun idx => trmsg idx pp) t h q).
Proof.
move=> hm.
elim: h => [|h ih] q /=.
- exact: (@kprog_bind cls p _ _ (msgp (addn (muln t (expn 2 slh_xmss_height)) q))
    (fun m => pleaf_prog cls (l, t, q) m xs keys0)
    (vmsg (addn (muln t (expn 2 slh_xmss_height)) q))
    (trmsg (addn (muln t (expn 2 slh_xmss_height)) q))
    (fun m pp => pleaf_val pp (l, t, q) m xs keys0)
    (fun m pp => pleaf_trace pp (l, t, q) m xs keys0)
    (hm _) (fun m => kprog_pleaf cls p (l, t, q) m xs keys0)).
- have hb := @kprog_bind cls p _ _ _ _ _ _ _ _ (ih q.*2)
    (fun a => @kprog_bind cls p _ _ _ _ _ _ _ _ (ih q.*2.+1)
      (fun b => kprog_hcall cls p
        (shrincs_slh_xmss_address (l, t, 0) h.+1 q) [:: a; b] erefl)).
  apply: kprog_conv hb.
  + by move=> pp.
  + by move=> pp; rewrite catA.
Qed.

Arguments pxnode_prog : simpl never.
Arguments pxnode_val : simpl never.
Arguments pxnode_trace : simpl never.

Fixpoint pmsg_prog (l : nat) : nat -> raw_code (bytes 16) :=
  match l with
  | 0 => msg0p
  | l'.+1 => fun idx =>
      pxnode_prog l' (pmsg_prog l') idx slh_xmss_height 0
  end.

Fixpoint pmsg_val (pp : bytes 16) (l : nat) : nat -> bytes 16 :=
  match l with
  | 0 => fun idx => vm0 idx pp
  | l'.+1 => fun idx =>
      pxnode_val pp l' (pmsg_val pp l') idx slh_xmss_height 0
  end.

Fixpoint pmsg_trace (pp : bytes 16) (l : nat) : nat -> seq tcr_call :=
  match l with
  | 0 => fun idx => tr0 idx pp
  | l'.+1 => fun idx =>
      pxnode_trace pp l' (pmsg_val pp l') (pmsg_trace pp l') idx slh_xmss_height 0
  end.

Lemma kprog_pmsg l idx :
  kprog cls p (pmsg_prog l idx) (fun pp => pmsg_val pp l idx)
    (fun pp => pmsg_trace pp l idx).
Proof.
elim: l idx => [|l ih] idx.
- exact: hm0.
- exact: (kprog_pxnode l (pmsg_prog l)
    (fun idx pp => pmsg_val pp l idx) (fun idx pp => pmsg_trace pp l idx)
    idx slh_xmss_height ih 0).
Qed.

End PTree.

Local Transparent ud_chains.
Lemma ud_chains_intro a i :
  a \in slh_wots_keys -> i < slh_chain_count -> (a, i) \in ud_chains.
Proof.
move=> ha hi.
rewrite /ud_chains.
apply/flattenP.
exists [seq (a, j) | j <- iota 0 slh_chain_count].
- apply/mapP; exists a => //.
- apply/mapP; exists i => //.
  by rewrite mem_iota add0n hi.
Qed.

Local Opaque ud_chains.

Lemma pends_val_ud pp a m xs keys0 :
  size xs = ud_fcap -> a \in slh_wots_keys ->
  pends_val pp a m xs keys0 =
  ud_ends ud_fpos (ud_lookup (ud_fkeys true pp xs keys0)) (ud_fkeys true pp xs keys0)
    pp a m.
Proof.
move=> hsz ha.
rewrite /pends_val /ud_ends.
apply: (eq_from_nth (x0 := zeros 16)).
- by rewrite !size_map.
- move=> i hi.
  rewrite size_map size_iota in hi.
  rewrite (nth_map 0) ?size_iota // (nth_map 0) ?size_iota // !nth_iota // add0n.
  rewrite ud_secret_fkeys.
  symmetry.
  have hc := ud_chains_intro a i ha hi.
  have hv := ud_chain_val pp xs keys0 a i (ud_digit m i) hsz hc (ud_digit_lt m i).
  exact: hv.
Qed.

Lemma pleaf_val_ud pp a m xs keys0 :
  size xs = ud_fcap -> a \in slh_wots_keys ->
  pleaf_val pp a m xs keys0 =
  ud_leaf ud_fpos (ud_lookup (ud_fkeys true pp xs keys0)) (ud_fkeys true pp xs keys0)
    pp a m.
Proof.
move=> hsz ha.
by rewrite /pleaf_val /ud_leaf (pends_val_ud pp a m xs keys0 hsz ha).
Qed.

(** The trees of consecutive layers. *)
Lemma layer_trees_step l :
  l < 4 -> slh_layer_trees l = expn 2 slh_xmss_height * slh_layer_trees l.+1.
Proof.
move=> hl.
rewrite /slh_layer_trees.
have e : slh_xmss_height * (slh_layer_count - l - 1) =
    slh_xmss_height + slh_xmss_height * (slh_layer_count - l.+1 - 1).
{ by case: l hl => [|[|[|[|l]]]] hl //; move: hl; rewrite !ltnS. }
by rewrite e expnD.
Qed.

Lemma layer_trees_top : slh_layer_trees 4 = 1.
Proof. by []. Qed.

Section PValues.
Context (xs : seq (bytes 16)) (keys0 : shrincs_slh_secret_table)
  (hsz : size xs = ud_fcap) (pp : bytes 16).
Let K := ud_fkeys true pp xs keys0.

Lemma pxnode_val_ud l t (msgv msgf : nat -> bytes 16) :
  l < slh_layer_count -> t < slh_layer_trees l ->
  (forall q, q < expn 2 slh_xmss_height ->
    msgv (addn (muln t (expn 2 slh_xmss_height)) q) =
    msgf (addn (muln t (expn 2 slh_xmss_height)) q)) ->
  forall h q, q.+1 * expn 2 h <= expn 2 slh_xmss_height ->
  pxnode_val xs keys0 pp l msgv t h q =
  ud_xnode ud_fpos (ud_lookup K) K pp msgf l t h q.
Proof.
move=> hl ht hm.
elim=> [|h ih] q hq.
- rewrite /= expn0 muln1 in hq.
  rewrite /pxnode_val /ud_xnode.
  rewrite (pleaf_val_ud pp (l, t, q) _ xs keys0 hsz
    (slh_wots_keys_in l t q hl ht hq)).
  by rewrite hm.
- have e : q.+1 * expn 2 h.+1 = q.*2.+2 * expn 2 h
    by rewrite expnS mulnA muln2 doubleS.
  rewrite e in hq.
  have hq0 : q.*2.+1 * expn 2 h <= expn 2 slh_xmss_height :=
    leq_trans (leq_mul (leqnSn _) (leqnn _)) hq.
  have e1 : pxnode_val xs keys0 pp l msgv t h.+1 q =
    shrincs_slh_sha256_hash pp (shrincs_slh_xmss_address (l, t, 0) h.+1 q)
      [:: pxnode_val xs keys0 pp l msgv t h q.*2;
          pxnode_val xs keys0 pp l msgv t h q.*2.+1] := erefl.
  have e2 : ud_xnode ud_fpos (ud_lookup K) K pp msgf l t h.+1 q =
    shrincs_slh_sha256_hash pp (shrincs_slh_xmss_address (l, t, 0) h.+1 q)
      [:: ud_xnode ud_fpos (ud_lookup K) K pp msgf l t h q.*2;
          ud_xnode ud_fpos (ud_lookup K) K pp msgf l t h q.*2.+1] := erefl.
  by rewrite e1 e2 (ih q.*2 hq0) (ih q.*2.+1 hq).
Qed.

Definition pnm (l : nat) : nat :=
  if l == 0 then slh_layer_trees 0 * expn 2 slh_xmss_height
  else slh_layer_trees l.-1.

Lemma pmsg_val_ud (vm0 : nat -> bytes 16 -> bytes 16) :
  (forall idx, idx < pnm 0 ->
    vm0 idx pp = ud_msg ud_fpos (ud_lookup K) K pp 0 idx) ->
  forall l idx, l <= slh_layer_count -> idx < pnm l ->
  pmsg_val xs keys0 vm0 pp l idx = ud_msg ud_fpos (ud_lookup K) K pp l idx.
Proof.
move=> hv0.
elim=> [|l ih] idx hl hidx.
- exact: hv0.
- have hl5 : l < slh_layer_count := hl.
  have hidx' : idx < slh_layer_trees l by move: hidx; rewrite /pnm /=.
  have e1 : pmsg_val xs keys0 vm0 pp l.+1 idx =
    pxnode_val xs keys0 pp l (pmsg_val xs keys0 vm0 pp l) idx slh_xmss_height 0
    := erefl.
  have e2 : ud_msg ud_fpos (ud_lookup K) K pp l.+1 idx =
    ud_xnode ud_fpos (ud_lookup K) K pp
      (ud_msg ud_fpos (ud_lookup K) K pp l) l idx slh_xmss_height 0 := erefl.
  rewrite e1 e2.
  apply: pxnode_val_ud => //.
  + move=> q hq.
    apply: ih.
    * exact: ltnW hl5.
    * have hb := idx_lt (expn 2 slh_xmss_height) q idx (slh_layer_trees l) hq hidx'.
      rewrite /pnm.
      case h0: (l == 0).
      { move/eqP: h0 => e; rewrite e in hb.
        by rewrite [slh_layer_trees 0 * _]mulnC. }
      { have hpos : 0 < l by rewrite lt0n h0.
        have hlt : l.-1 < 4 by rewrite -ltnS prednK //; exact: hl5.
        have es := layer_trees_step l.-1 hlt.
        by rewrite es prednK. }
Qed.
End PValues.

(* ------------------------------------------------------------------ *)
(** ** The messages of the first layer *)

Lemma slh_iota_tuple' {T : Type} (f : nat -> T) n :
  [seq f j | j <- iota 0 n] = ([tuple f j | j < n] : seq T).
Proof. by rewrite -val_enum_ord -map_comp. Qed.

Lemma ud_fors_secret pp xs keys0 a i :
  slh_fors_secret (ud_fkeys true pp xs keys0) a i = slh_fors_secret keys0 a i.
Proof.
rewrite /slh_fors_secret /ud_fkeys.
rewrite getm_stack_out //.
apply/negP => hin.
have [n hb] := ud_schedule_in_block _ _ hin.
have h7 := ud_block_tag _ _ hb.
by move: h7; rewrite /ud_tag /shrincs_slh_fors_prf_address.
Qed.

Lemma ud_fors_node pp xs keys0 a h i :
  slh_fors_node_val pp (ud_fkeys true pp xs keys0) a h i =
  slh_fors_node_val pp keys0 a h i.
Proof.
elim: h i => [|h ih] i.
- by rewrite !slh_fors_node_val0 ud_fors_secret.
- by rewrite !slh_fors_node_valS !ih.
Qed.

Definition pvm0 (keys0 : shrincs_slh_secret_table) (idx : nat) (pp : bytes 16) :
    bytes 16 :=
  shrincs_slh_sha256_hash pp (shrincs_slh_fors_roots_address (slh_fors_inst idx))
    (slh_fors_roots_val pp keys0 (slh_fors_inst idx)).

Lemma ud_msg0_val pp xs keys0 idx :
  ud_msg ud_fpos (ud_lookup (ud_fkeys true pp xs keys0)) (ud_fkeys true pp xs keys0)
    pp 0 idx = pvm0 keys0 idx pp.
Proof.
rewrite /pvm0 /slh_fors_roots_val.
have e : ud_msg ud_fpos (ud_lookup (ud_fkeys true pp xs keys0))
    (ud_fkeys true pp xs keys0) pp 0 idx =
  shrincs_slh_sha256_hash pp (shrincs_slh_fors_roots_address (slh_fors_inst idx))
    [seq slh_fors_node_val pp (ud_fkeys true pp xs keys0) (slh_fors_inst idx)
      slh_fors_height j | j <- iota 0 slh_fors_count].
{ rewrite (slh_iota_tuple' (fun j => slh_fors_node_val pp
    (ud_fkeys true pp xs keys0) (slh_fors_inst idx) slh_fors_height j)).
  reflexivity. }
rewrite e.
congr (shrincs_slh_sha256_hash _ _ _).
apply: eq_map => j.
exact: ud_fors_node.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Validity *)

Section PValid.
Context (cls : tweak -> bool) (L : Locations).

Lemma pchain_prog_valid a i d sec x :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (pchain_prog cls a i d sec x).
Proof.
rewrite /pchain_prog.
case: (d == 0).
- exact: chain_prog_valid.
- eapply valid_bind; first exact: route_call_valid.
  move=> y; exact: chain_prog_valid.
Qed.

Lemma pleaf_prog_valid a m xs keys0 :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (pleaf_prog cls a m xs keys0).
Proof.
rewrite /pleaf_prog /pends_prog.
eapply valid_bind.
- apply: mapM_valid => i; exact: pchain_prog_valid.
- move=> ends; exact: hcall_valid.
Qed.

Lemma pxnode_prog_valid xs keys0 l msgp t h q :
  (forall idx, ValidCode L (smtcr.I_SMTCR shrincs_thf) (msgp idx)) ->
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (pxnode_prog cls xs keys0 l msgp t h q).
Proof.
move=> hm.
elim: h q => [|h ih] q.
- eapply valid_bind; first exact: hm.
  move=> m; exact: pleaf_prog_valid.
- eapply valid_bind; first exact: ih.
  move=> a; eapply valid_bind; first exact: ih.
  move=> b; exact: hcall_valid.
Qed.

Lemma pmsg_prog_valid xs keys0 (msg0p : nat -> raw_code (bytes 16)) l idx :
  (forall idx, ValidCode L (smtcr.I_SMTCR shrincs_thf) (msg0p idx)) ->
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (pmsg_prog cls xs keys0 msg0p l idx).
Proof.
move=> hm.
elim: l idx => [|l ih] idx.
- exact: hm.
- exact: (pxnode_prog_valid xs keys0 l _ idx slh_xmss_height 0 ih).
Qed.

End PValid.

(* ------------------------------------------------------------------ *)
(** ** The universe of the chain collision hop *)

Definition pmsg0p (keys0 : shrincs_slh_secret_table) (idx : nat) :
    raw_code (bytes 16) :=
  slh_fors_inst_prog slh_wots_chain_class keys0 (slh_fors_inst idx).

Definition ptr0 (keys0 : shrincs_slh_secret_table) (idx : nat) (pp : bytes 16) :
    seq tcr_call :=
  slh_fors_inst_trace pp keys0 (slh_fors_inst idx).

Lemma kprog_pmsg0 p keys0 idx :
  kprog slh_wots_chain_class p (pmsg0p keys0 idx) (pvm0 keys0 idx) (ptr0 keys0 idx).
Proof. exact: (kprog_slh_fors_inst slh_wots_chain_class p keys0 (slh_fors_inst idx)). Qed.

Definition puniv (xs : seq (bytes 16)) (keys0 : shrincs_slh_secret_table) :
    raw_code 'unit :=
  _ ← pmsg_prog slh_wots_chain_class xs keys0 (pmsg0p keys0) slh_layer_count 0 ;;
  ret tt.

Definition pcalls (pp : bytes 16) (xs : seq (bytes 16))
    (keys0 : shrincs_slh_secret_table) : seq tcr_call :=
  pmsg_trace xs keys0 (pvm0 keys0) (ptr0 keys0) pp slh_layer_count 0.

Lemma kprog_puniv p xs keys0 :
  kprog slh_wots_chain_class p (puniv xs keys0) (fun _ => tt)
    (fun pp => pcalls pp xs keys0).
Proof.
rewrite /puniv.
have hm := kprog_pmsg slh_wots_chain_class p xs keys0 (pmsg0p keys0) (pvm0 keys0)
  (ptr0 keys0) (kprog_pmsg0 p keys0) slh_layer_count 0.
have hb := @kprog_bind slh_wots_chain_class p _ _ _ (fun _ => ret tt) _ _ (fun _ _ => tt)
  (fun _ _ => [::]) hm (fun _ => kprog_ret slh_wots_chain_class p tt).
apply: kprog_conv hb.
- by [].
- by move=> pp; rewrite /pcalls cats0.
Qed.

Lemma puniv_valid L xs keys0 :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (puniv xs keys0).
Proof.
rewrite /puniv.
eapply valid_bind.
- apply: pmsg_prog_valid => idx.
  exact: slh_fors_inst_prog_valid.
- move=> _; exact: valid_ret.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The keys visited by the universe *)

Lemma ch1 q h : q.*2 * expn 2 h = q * expn 2 h.+1.
Proof. by rewrite expnS [q * (2 * _)]mulnA muln2. Qed.

Lemma ch2 q h : q.*2.+2 * expn 2 h = q.+1 * expn 2 h.+1.
Proof. by rewrite expnS [q.+1 * (2 * _)]mulnA muln2 doubleS. Qed.

Section PKeys.
Context (mk : nat -> seq shrincs_slh_coord).

Fixpoint pxkeys (l t h : nat) : nat -> seq shrincs_slh_coord :=
  match h with
  | 0 => fun q => mk (addn (muln t (expn 2 slh_xmss_height)) q) ++ [:: (l, t, q)]
  | h'.+1 => fun q => pxkeys l t h' q.*2 ++ pxkeys l t h' q.*2.+1
  end.

Lemma pxkeys_mem l t h q k :
  k \in pxkeys l t h q ->
  exists q', [/\ q * expn 2 h <= q', q' < q.+1 * expn 2 h &
    (k = (l, t, q') \/ k \in mk (addn (muln t (expn 2 slh_xmss_height)) q'))].
Proof.
elim: h q => [|h ih] q.
- rewrite /= mem_cat inE => /orP [hk | /eqP ->].
  + by exists q; split; [rewrite expn0 muln1 | rewrite expn0 muln1 | right].
  + by exists q; split; [rewrite expn0 muln1 | rewrite expn0 muln1 | left].
- rewrite /= mem_cat => /orP [hk | hk].
  + have [q' [h1 h2 h3]] := ih _ hk.
    exists q'; split => //.
    * by rewrite -ch1.
    * rewrite -ch2.
      apply: leq_trans h2 _.
      exact: leq_mul (leqnSn _) (leqnn _).
  + have [q' [h1 h2 h3]] := ih _ hk.
    exists q'; split => //.
    * rewrite -ch1.
      apply: leq_trans _ h1.
      exact: leq_mul (leqnSn _) (leqnn _).
    * by rewrite -ch2.
Qed.
End PKeys.
