(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.dspr

    Finite fibers and canonical terminal probabilities for the public signed
    DSPR experiment. *)

From Shrincs.internal.ssprove.lib Require Import
  prelude toolkit.byte_sampling toolkit.batch_map.
From Shrincs Require Export games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Module dspr := Shrincs.games.dspr.

Definition fiber {X : finType} {Y : eqType} (f : X -> Y) (y : Y) : seq X :=
  [seq x <- enum X | f x == y].

Lemma fiber_uniq (X : finType) (Y : eqType) (f : X -> Y) y :
  uniq (fiber f y).
Proof. exact: filter_uniq (enum_uniq X). Qed.

Lemma mem_fiber (X : finType) (Y : eqType) (f : X -> Y) x y :
  (x \in fiber f y) = (f x == y).
Proof. by rewrite /fiber mem_filter mem_enum andbT. Qed.

Lemma fiber_self (X : finType) (Y : eqType) (f : X -> Y) x :
  x \in fiber f (f x).
Proof. by rewrite mem_fiber eqxx. Qed.

Section Terminal.
Import dspr.
Context (T : thf) (encode : node -> th_M T).

Lemma dspr_check_ready b j guess h pp :
  get_heap h done_loc = false -> get_heap h revealed_loc = true ->
  get_heap h (pp_loc T) = Some pp ->
  dfst (Pr_code (check_body T encode b (j, guess)) h) true =
    match getm (get_heap h (targets_loc T)) j with
    | None => 0
    | Some (t, x) =>
        (if b then has_second_preimage T encode pp t x == guess
         else has_second_preimage T encode pp t x)%:R
    end.
Proof.
move=> hd hr hp.
rewrite /check_body Pr_code_get hd Pr_code_get hr Pr_code_get hp
  Pr_code_get Pr_code_put.
case: (getm _ j) => [[t x]|];
  by rewrite Pr_code_ret (dmargin_dunit (_, _) fst) dunit1E ?eqb_id.
Qed.

(** The baseline is subtracted once. A wrong guess on a nonsingleton
    fiber contributes a negative term before the final positive part. *)
Lemma dspr_check_signed j guess h pp :
  get_heap h done_loc = false -> get_heap h revealed_loc = true ->
  get_heap h (pp_loc T) = Some pp ->
  dfst (Pr_code (check_body T encode true (j, guess)) h) true -
    dfst (Pr_code (check_body T encode false (j, guess)) h) true =
    match getm (get_heap h (targets_loc T)) j with
    | None => 0
    | Some (t, x) =>
        if guess then 0 else if has_second_preimage T encode pp t x then -1 else 1
    end.
Proof.
move=> hd hr hp.
rewrite !(dspr_check_ready _ _ _ _ pp) //.
case: (getm _ j) => [[t x]|]; last by rewrite subrr.
case: guess; case: (has_second_preimage T encode pp t x);
  by rewrite /= ?subrr ?subr0 ?sub0r.
Qed.

End Terminal.

Section SignedTerminal.
Context (T : thf) (encode : dspr.node -> th_M T).

(** Invalid terminal states have no outcome in either experiment. *)
Definition dspr_terminal_outcome (candidate : nat * bool) (h : heap) :
    option bool :=
  if get_heap h dspr.done_loc then None else
  if get_heap h dspr.revealed_loc then
    match get_heap h (dspr.pp_loc T) with
    | None => None
    | Some pp =>
        match getm (get_heap h (dspr.targets_loc T)) candidate.1 with
        | None => None
        | Some (t, x) => Some (dspr.has_second_preimage T encode pp t x)
        end
    end
  else None.

Lemma dspr_check_probability b candidate h :
  dfst (Pr_code (dspr.check_body T encode b candidate) h) true =
    match dspr_terminal_outcome candidate h with
    | None => 0
    | Some sp => (if b then sp == candidate.2 else sp)%:R
    end.
Proof.
have hz : dfst (dnull : {distr (bool * heap) / R}) true = 0.
{ by rewrite dmarginE dlet_null_ext dnullE. }
rewrite /dspr_terminal_outcome /dspr.check_body Pr_code_get.
case: (get_heap h dspr.done_loc).
- by rewrite /= Pr_code_sample dlet_null_ext hz.
- rewrite /= Pr_code_get.
  case: (get_heap h dspr.revealed_loc).
  2: by rewrite /= Pr_code_sample dlet_null_ext hz.
  rewrite /= Pr_code_get.
  case: (get_heap h (dspr.pp_loc T)) => [pp|].
  2: by rewrite /= Pr_code_sample dlet_null_ext hz.
  rewrite /= Pr_code_get Pr_code_put.
  case: (getm (get_heap h (dspr.targets_loc T)) candidate.1) => [[t x]|];
    by rewrite Pr_code_ret (dmargin_dunit (_, _) fst) dunit1E ?eqb_id.
Qed.

(** The exact signed identity, including every aborting or absent-target
    state. Negative contributions are retained before taking an expectation. *)
Lemma dspr_check_signed_total candidate h :
  dfst (Pr_code (dspr.check_body T encode true candidate) h) true -
    dfst (Pr_code (dspr.check_body T encode false candidate) h) true =
    match dspr_terminal_outcome candidate h with
    | None => 0
    | Some sp => if candidate.2 then 0 else if sp then -1 else 1
    end.
Proof.
rewrite !dspr_check_probability.
case: (dspr_terminal_outcome candidate h) => [sp|]; last by rewrite subrr.
case: candidate.2; case: sp;
  by rewrite /= ?subrr ?subr0 ?sub0r.
Qed.

End SignedTerminal.

Section PrefixExpectation.
Context (T : thf) (encode : dspr.node -> th_M T).

Definition dspr_terminal_event (sp : bool) candidate h :=
  match dspr_terminal_outcome T encode candidate h with
  | None => false
  | Some actual => ~~ candidate.2 && (actual == sp)
  end.

Lemma dspr_check_balance candidate h :
  dfst (Pr_code (dspr.check_body T encode true candidate) h) true +
    (dspr_terminal_event true candidate h)%:R =
  dfst (Pr_code (dspr.check_body T encode false candidate) h) true +
    (dspr_terminal_event false candidate h)%:R.
Proof.
rewrite !dspr_check_probability /dspr_terminal_event.
case: (dspr_terminal_outcome T encode candidate h) => [sp|];
  last by rewrite !addr0.
case: candidate.2; case: sp; by rewrite /= ?addr0 ?add0r.
Qed.

(** Average over the complete prefix first. The negative event is subtracted
    once, and neither event depends on a finite transcript assumption. *)
Lemma dspr_prefix_signed (c : raw_code ('nat × 'bool)) h :
  dfst (Pr_code (candidate ← c ;;
    dspr.check_body T encode true candidate) h) true -
  dfst (Pr_code (candidate ← c ;;
    dspr.check_body T encode false candidate) h) true =
  (\dlet_(ch <- Pr_code c h)
    dunit (dspr_terminal_event false ch.1 ch.2)) true -
  (\dlet_(ch <- Pr_code c h)
    dunit (dspr_terminal_event true ch.1 ch.2)) true.
Proof.
pose mu := Pr_code c h.
pose f b (ch : (nat * bool) * heap) :=
  dfst (Pr_code (dspr.check_body T encode b ch.1) ch.2).
pose ev b (ch : (nat * bool) * heap) : {distr bool / R} :=
  dunit (dspr_terminal_event b ch.1 ch.2).
pose wgt (v : (nat * bool) * heap -> {distr bool / R}) ch :=
  mu ch * v ch true.
have hn v ch : 0 <= wgt v ch by rewrite /wgt mulr_ge0 ?ge0_mu.
have hsum v : summable (wgt v) by exact: summable_mlet.
have hadd v w : PosSum.psum (wgt v) + PosSum.psum (wgt w) =
    PosSum.psum (fun ch => mu ch * (v ch true + w ch true)).
{ rewrite -psumD //.
  apply: eq_psum => ch.
  by rewrite /wgt /= mulrDr. }
have hb : PosSum.psum (wgt (f true)) + PosSum.psum (wgt (ev true)) =
    PosSum.psum (wgt (f false)) + PosSum.psum (wgt (ev false)).
{ rewrite !hadd.
  apply: eq_psum => [[candidate h']] /=.
  by rewrite /f /ev !dunit1E !eqb_id dspr_check_balance. }
rewrite !Pr_code_bind !dfst_dlet_commut !dletE.
change (PosSum.psum (wgt (f true)) - PosSum.psum (wgt (f false)) =
  PosSum.psum (wgt (ev false)) - PosSum.psum (wgt (ev true))).
have -> : PosSum.psum (wgt (f true)) - PosSum.psum (wgt (f false)) =
    (PosSum.psum (wgt (f true)) + PosSum.psum (wgt (ev true))) -
    (PosSum.psum (wgt (f false)) + PosSum.psum (wgt (ev true))) by ring.
rewrite hb.
ring.
Qed.

End PrefixExpectation.

Section PrefixLink.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat).

Lemma dspr_prefix_link (LA : Locations) (U : choice_type) (c : raw_code U)
    (vc : ValidCode LA (dspr.I_DSPR_prefix T) c) :
  code_link c (dspr.DSPR_game T encode target_class p true) =
  code_link c (dspr.DSPR_game T encode target_class p false).
Proof.
elim: vc => [x|o x k ho vk ih|l k hl vk ih|l x k hl vk ih|op k vk ih] /=.
- reflexivity.
- apply: bind_cong.
  + fmap_invert ho; simplify_linking; reflexivity.
  + apply: functional_extensionality => y.
    exact: ih.
- congr getr.
  apply: functional_extensionality => y.
  exact: ih.
- by rewrite ih.
- congr sampler.
  apply: functional_extensionality => y.
  exact: ih.
Qed.

End PrefixLink.

Section CanonicalSigned.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat).
Context (B : package (dspr.I_DSPR_prefix T) dspr.candidate_export).

Let G b := dspr.DSPR_game T encode target_class p b.
Let A := dspr.measure T B.
Let pi := fresh (G true : nom_package) (A : nom_package).
Let c := pi ∙ resolve B (mkopsig dspr.DRUN 'unit ('nat × 'bool)) tt.

Lemma dspr_measure_probability b :
  Pr' (A ∘ G b)%sep true =
  dfst (Pr_code (candidate ← code_link c (G b) ;;
    dspr.check_body T encode b candidate) empty_heap) true.
Proof.
have hd : disj (pi ∙ (A : nom_package)) (G b : nom_package).
{ have ht : disj (pi ∙ (A : nom_package)) (G true : nom_package)
    by rewrite disjC; exact: fresh_disjoint.
  exact: ht. }
rewrite -{1}(@rename_alpha _ (A : nom_package) pi).
rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link.
rewrite -rename_resolve /A /dspr.measure /resolve /= coerce_kleisliE
  mcode_bind code_link_bind.
congr (dfst (Pr_code _ empty_heap) true).
apply: bind_cong; first reflexivity.
apply: functional_extensionality => candidate.
cbn [rename rename_code_def code_link].
simplify_linking.
change (bind (dspr.check_body T encode b candidate) (fun x => ret x) =
  dspr.check_body T encode b candidate).
exact: bind_ret.
Qed.

(** The canonical public experiment uses the same prefix distribution in
    both branches. A false guess on a nonsingleton fiber is a negative event. *)
Lemma dspr_canonical_signed :
  Pr' (A ∘ G true)%sep true - Pr' (A ∘ G false)%sep true =
  (\dlet_(ch <- Pr_code (code_link c (G true)) empty_heap)
    dunit (dspr_terminal_event T encode false ch.1 ch.2)) true -
  (\dlet_(ch <- Pr_code (code_link c (G true)) empty_heap)
    dunit (dspr_terminal_event T encode true ch.1 ch.2)) true.
Proof.
have vc : ValidCode (pi ∙ loc B) (dspr.I_DSPR_prefix T) c.
{ apply: mcode_valid.
  eapply valid_resolve; first exact: pack_valid.
  by fmap_solve. }
have hc := dspr_prefix_link T encode target_class p _ _ _ vc.
have ht := dspr_measure_probability true.
have hf := dspr_measure_probability false.
have he := congr1
  (fun prefix => dfst (Pr_code (candidate ← prefix ;;
    dspr.check_body T encode false candidate) empty_heap) true) (esym hc).
have hf' := eq_trans hf he.
have hs := congr2 (fun a b : R => a - b) ht hf'.
exact: eq_trans hs
  (dspr_prefix_signed T encode (code_link c (G true)) empty_heap).
Qed.

Lemma dspr_canonical_advantage :
  dspr.AdvOf (fun b => G b) B = Num.max 0
    ((\dlet_(ch <- Pr_code (code_link c (G true)) empty_heap)
      dunit (dspr_terminal_event T encode false ch.1 ch.2)) true -
     (\dlet_(ch <- Pr_code (code_link c (G true)) empty_heap)
      dunit (dspr_terminal_event T encode true ch.1 ch.2)) true).
Proof.
exact: (congr1 (fun x : R => Num.max 0 x) dspr_canonical_signed).
Qed.

End CanonicalSigned.

Section DsprCommit.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat).

Definition dspr_commit (tx : th_T T * dspr.node) h :=
  set_heap
    (set_heap h (dspr.targets_loc T)
      (setm (get_heap h (dspr.targets_loc T))
        (size (get_heap h (dspr.tweaks_loc T))) tx))
    (dspr.tweaks_loc T) (rcons (get_heap h (dspr.tweaks_loc T)) tx.1).

Lemma dspr_query_ready b t x h pp :
  get_heap h dspr.done_loc = false ->
  get_heap h dspr.revealed_loc = false ->
  get_heap h (dspr.pp_loc T) = Some pp ->
  target_class t -> (size (get_heap h (dspr.tweaks_loc T)) < p)%nat ->
  t \notin get_heap h (dspr.tweaks_loc T) ->
  Pr_code (resolve (dspr.DSPR_game T encode target_class p b)
    (mkopsig dspr.DQUERY (th_T T × dspr.node) (th_N T)) (t, x)) h =
  dunit (th_eval T pp t (encode x), dspr_commit (t, x) h).
Proof.
move=> hd hr hp hc hb ht.
simplify_linking.
rewrite Pr_code_get hd /= hc /= Pr_code_get hr /= Pr_code_get hb /= ht /=
  Pr_code_get !Pr_code_put Pr_code_get.
rewrite !get_set_heap_neq // hp /= Pr_code_ret.
reflexivity.
Qed.

End DsprCommit.

Section DsprBatch.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat).

Definition dspr_commit_batch (txs : seq (th_T T * dspr.node)) h :=
  foldl (fun h tx => dspr_commit T tx h) h txs.

Lemma dspr_batch_ready b txs h pp :
  get_heap h dspr.done_loc = false ->
  get_heap h dspr.revealed_loc = false ->
  get_heap h (dspr.pp_loc T) = Some pp ->
  all target_class (map fst txs) ->
  uniq (get_heap h (dspr.tweaks_loc T) ++ map fst txs) ->
  (size (get_heap h (dspr.tweaks_loc T)) + size txs <= p)%nat ->
  Pr_code (query_list (fun tx =>
    resolve (dspr.DSPR_game T encode target_class p b)
      (mkopsig dspr.DQUERY (th_T T × dspr.node) (th_N T)) tx) txs) h =
  dunit (map (fun tx => th_eval T pp tx.1 (encode tx.2)) txs,
    dspr_commit_batch txs h).
Proof.
elim: txs h => [|[t x] txs ih] h /=.
- move=> _ _ _ _ _ _.
  exact: Pr_code_ret.
- move=> hd hr hp /andP[hc hall] hu hb.
  have hf : t \notin get_heap h (dspr.tweaks_loc T).
  { move: hu.
    rewrite cat_uniq /=.
    move/and3P=> [_ /norP[hf _] _].
    exact: hf. }
  have hbfirst : (size (get_heap h (dspr.tweaks_loc T)) < p)%nat.
  { apply: (leq_trans _ hb).
    by rewrite addnS ltnS leq_addr. }
  pose h' := dspr_commit T (t, x) h.
  have hd' : get_heap h' dspr.done_loc = false
    by rewrite /h' /dspr_commit !get_set_heap_neq.
  have hr' : get_heap h' dspr.revealed_loc = false
    by rewrite /h' /dspr_commit !get_set_heap_neq.
  have hp' : get_heap h' (dspr.pp_loc T) = Some pp
    by rewrite /h' /dspr_commit !get_set_heap_neq.
  have hw' : get_heap h' (dspr.tweaks_loc T) =
      rcons (get_heap h (dspr.tweaks_loc T)) t
    by rewrite /h' /dspr_commit get_set_heap_eq.
  have hu' : uniq (get_heap h' (dspr.tweaks_loc T) ++ map fst txs).
  { by rewrite hw' -cats1 -catA. }
  have hb' : (size (get_heap h' (dspr.tweaks_loc T)) + size txs <= p)%nat.
  { by rewrite hw' size_rcons addSn -addnS. }
  rewrite Pr_code_bind
    (dspr_query_ready T encode target_class p b t x h pp hd hr hp hc hbfirst hf)
    dlet_unit_ext /= Pr_code_bind (ih h' hd' hr' hp' hall hu' hb')
    dlet_unit_ext /= Pr_code_ret.
  reflexivity.
Qed.

End DsprBatch.

Section DsprSeed.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat).

Lemma dspr_query_sample b t x h :
  get_heap h dspr.done_loc = false ->
  get_heap h dspr.revealed_loc = false ->
  get_heap h (dspr.pp_loc T) = None ->
  target_class t -> (size (get_heap h (dspr.tweaks_loc T)) < p)%nat ->
  t \notin get_heap h (dspr.tweaks_loc T) ->
  Pr_code (resolve (dspr.DSPR_game T encode target_class p b)
    (mkopsig dspr.DQUERY (th_T T × dspr.node) (th_N T)) (t, x)) h =
  \dlet_(pp <- Pr_fst (th_dPP T))
    dunit (th_eval T pp t (encode x),
      set_heap (dspr_commit T (t, x) h) (dspr.pp_loc T) (Some pp)).
Proof.
move=> hd hr hp hc hb ht.
simplify_linking.
rewrite Pr_code_get hd /= hc /= Pr_code_get hr /= Pr_code_get hb /= ht /=
  Pr_code_get !Pr_code_put Pr_code_get.
rewrite !get_set_heap_neq // hp /=.
rewrite bind_assoc (Pr_code_fst (prog_valid (th_dPP T))).
apply: eq_dlet => pp.
by rewrite /= Pr_code_put Pr_code_ret.
Qed.

End DsprSeed.

Lemma dspr_commit_seed (T : thf) tx h pp :
  dspr_commit T tx (set_heap h (dspr.pp_loc T) (Some pp)) =
    set_heap (dspr_commit T tx h) (dspr.pp_loc T) (Some pp).
Proof.
rewrite /dspr_commit !get_set_heap_neq //.
rewrite (set_heap_commut h (dspr.pp_loc T) _ (dspr.targets_loc T) _) //
  (set_heap_commut _ (dspr.pp_loc T) _ (dspr.tweaks_loc T) _) //.
Qed.

Section DsprBatchSample.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat).

Lemma dspr_batch_sample b t x txs h :
  get_heap h dspr.done_loc = false ->
  get_heap h dspr.revealed_loc = false ->
  get_heap h (dspr.pp_loc T) = None ->
  all target_class (map fst ((t, x) :: txs)) ->
  uniq (get_heap h (dspr.tweaks_loc T) ++ map fst ((t, x) :: txs)) ->
  (size (get_heap h (dspr.tweaks_loc T)) + size ((t, x) :: txs) <= p)%nat ->
  Pr_code (query_list (fun tx =>
    resolve (dspr.DSPR_game T encode target_class p b)
      (mkopsig dspr.DQUERY (th_T T × dspr.node) (th_N T)) tx)
    ((t, x) :: txs)) h =
  \dlet_(pp <- Pr_fst (th_dPP T))
    dunit (map (fun tx => th_eval T pp tx.1 (encode tx.2)) ((t, x) :: txs),
      dspr_commit_batch T ((t, x) :: txs)
        (set_heap h (dspr.pp_loc T) (Some pp))).
Proof.
move=> hd hr hp /andP[hc hall] hu hb.
have hf : t \notin get_heap h (dspr.tweaks_loc T).
{ move: hu.
  rewrite cat_uniq /=.
  move/and3P=> [_ /norP[hf _] _].
  exact: hf. }
have hbfirst : (size (get_heap h (dspr.tweaks_loc T)) < p)%nat.
{ apply: (leq_trans _ hb).
  by rewrite /= addnS ltnS leq_addr. }
rewrite /= Pr_code_bind
  (dspr_query_sample T encode target_class p b t x h hd hr hp hc hbfirst hf)
  dlet_dlet_ext.
apply: eq_dlet => pp.
rewrite dlet_unit_ext /=.
pose h' := set_heap (dspr_commit T (t, x) h) (dspr.pp_loc T) (Some pp).
have hd' : get_heap h' dspr.done_loc = false
  by rewrite /h' /dspr_commit !get_set_heap_neq.
have hr' : get_heap h' dspr.revealed_loc = false
  by rewrite /h' /dspr_commit !get_set_heap_neq.
have hp' : get_heap h' (dspr.pp_loc T) = Some pp
  by rewrite /h' get_set_heap_eq.
have hw' : get_heap h' (dspr.tweaks_loc T) =
    rcons (get_heap h (dspr.tweaks_loc T)) t
  by rewrite /h' get_set_heap_neq // /dspr_commit get_set_heap_eq.
have hu' : uniq (get_heap h' (dspr.tweaks_loc T) ++ map fst txs).
{ by rewrite hw' -cats1 -catA. }
have hb' : (size (get_heap h' (dspr.tweaks_loc T)) + size txs <= p)%nat.
{ by rewrite hw' size_rcons addSn -addnS. }
rewrite Pr_code_bind
  (dspr_batch_ready T encode target_class p b txs h' pp hd' hr' hp' hall hu' hb')
  dlet_unit_ext /= Pr_code_ret.
by rewrite /dspr_commit_batch /= dspr_commit_seed.
Qed.

End DsprBatchSample.

Lemma dspr_commit_batch_tweaks (T : thf) txs h :
  get_heap (dspr_commit_batch T txs h) (dspr.tweaks_loc T) =
    get_heap h (dspr.tweaks_loc T) ++ map fst txs.
Proof.
elim: txs h => [|[t x] txs ih] h /=.
- by rewrite /dspr_commit_batch cats0.
- change (get_heap (dspr_commit_batch T txs (dspr_commit T (t, x) h))
    (dspr.tweaks_loc T) = get_heap h (dspr.tweaks_loc T) ++ t :: map fst txs).
  by rewrite ih /dspr_commit get_set_heap_eq -cats1 -catA.
Qed.

Lemma dspr_commit_batch_below (T : thf) txs h j :
  (j < size (get_heap h (dspr.tweaks_loc T)))%nat ->
  getm (get_heap (dspr_commit_batch T txs h) (dspr.targets_loc T)) j =
    getm (get_heap h (dspr.targets_loc T)) j.
Proof.
elim: txs h => [|[t x] txs ih] h hj; first reflexivity.
change (getm (get_heap (dspr_commit_batch T txs (dspr_commit T (t, x) h))
  (dspr.targets_loc T)) j = getm (get_heap h (dspr.targets_loc T)) j).
rewrite ih.
- by rewrite /dspr_commit get_set_heap_eq size_rcons ltnS; exact: ltnW hj.
- rewrite /dspr_commit get_set_heap_neq // get_set_heap_eq setmE.
  by rewrite (ltn_eqF hj).
Qed.

Lemma dspr_commit_batch_lookup (T : thf) txs h i :
  (i < size txs)%nat ->
  getm (get_heap (dspr_commit_batch T txs h) (dspr.targets_loc T))
    (size (get_heap h (dspr.tweaks_loc T)) + i)%nat =
  nth None (map Some txs) i.
Proof.
elim: txs h i => [|[t x] txs ih] h i; first by rewrite ltn0.
case: i => [|i] hi.
- change (getm (get_heap (dspr_commit_batch T txs (dspr_commit T (t, x) h))
    (dspr.targets_loc T)) (size (get_heap h (dspr.tweaks_loc T)) + 0)%nat =
    Some (t, x)).
  rewrite addn0 dspr_commit_batch_below.
  + by rewrite /dspr_commit get_set_heap_eq size_rcons.
  + by rewrite /dspr_commit get_set_heap_neq // get_set_heap_eq setmE eqxx.
- change (getm (get_heap (dspr_commit_batch T txs (dspr_commit T (t, x) h))
    (dspr.targets_loc T)) (size (get_heap h (dspr.tweaks_loc T)) + i.+1)%nat =
    nth None (map Some txs) i).
  have he : (size (get_heap h (dspr.tweaks_loc T)) + i.+1)%nat =
      (size (get_heap (dspr_commit T (t, x) h) (dspr.tweaks_loc T)) + i)%nat
    by rewrite /dspr_commit get_set_heap_eq size_rcons addnS addSn.
  rewrite he.
  apply: ih.
  exact: hi.
Qed.

Lemma dspr_commit_batch_above (T : thf) txs h j :
  (size (get_heap h (dspr.tweaks_loc T)) + size txs <= j)%nat ->
  getm (get_heap (dspr_commit_batch T txs h) (dspr.targets_loc T)) j =
    getm (get_heap h (dspr.targets_loc T)) j.
Proof.
elim: txs h => [|[t x] txs ih] h hj; first reflexivity.
change (getm (get_heap (dspr_commit_batch T txs (dspr_commit T (t, x) h))
  (dspr.targets_loc T)) j = getm (get_heap h (dspr.targets_loc T)) j).
rewrite ih.
- by rewrite /dspr_commit get_set_heap_eq size_rcons addSn -addnS.
- rewrite /dspr_commit get_set_heap_neq // get_set_heap_eq setmE.
  have hlt : (size (get_heap h (dspr.tweaks_loc T)) < j)%nat.
  { apply: (leq_trans _ hj).
    by rewrite /= addnS ltnS leq_addr. }
  by rewrite eq_sym (ltn_eqF hlt).
Qed.

Lemma dspr_commit_batch_empty (T : thf) txs h j :
  get_heap h (dspr.tweaks_loc T) = [::] ->
  get_heap h (dspr.targets_loc T) = emptym ->
  getm (get_heap (dspr_commit_batch T txs h) (dspr.targets_loc T)) j =
    nth None (map Some txs) j.
Proof.
move=> hw ht.
case hj: (j < size txs)%nat.
- have he := dspr_commit_batch_lookup T txs h j hj.
  by rewrite hw /= in he.
- have hb : (size (get_heap h (dspr.tweaks_loc T)) + size txs <= j)%nat
    by rewrite hw /= leqNgt hj.
  by rewrite (dspr_commit_batch_above T txs h j hb) ht /=
    nth_default // size_map leqNgt hj.
Qed.
