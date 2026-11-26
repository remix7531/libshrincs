(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.leaf_hop

    The FORS leaf-consistency hop (q7). The class is the height-zero FORS
    class. The universe queries the leaf call of every FORS secret of the
    virtual hypertree, in the order of the flat index, and the witness of an
    accepted forgery is a forged secret that has the honest leaf image. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.fors bridge.model bridge.table games fors.classes wots.classes wots.universe
  hypertree.forgery fors.parse.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  th_form filter hop.
From Stdlib Require Import BinInt.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(** One FORS instance per hypertree leaf, numbered by [tree * 512 + leaf]. *)
Definition slh_fors_instance_count : nat := 2 ^ 36 * 2 ^ slh_xmss_height.

Lemma slh_fors_instance_count_eq :
  slh_fors_instance_count = 2 ^ 36 * 2 ^ slh_xmss_height.
Proof. by rewrite /slh_fors_instance_count. Qed.

(** The count stays folded: no later goal may reduce the product. *)
Local Opaque slh_fors_instance_count.

Definition slh_fors_inst (I : nat) : shrincs_slh_coord :=
  (0, I %/ 2 ^ slh_xmss_height, I %% 2 ^ slh_xmss_height).

(** The secret leaves of one instance: ten trees of [2 ^ 13] leaves. *)
Definition slh_fors_span : nat := slh_fors_count * 2 ^ slh_fors_height.

Definition slh_fors_secret (keys : shrincs_slh_secret_table)
    (a : shrincs_slh_coord) (i : nat) : bytes 16 :=
  odflt (zeros 16) (getm keys (shrincs_slh_fors_prf_address a i)).

Lemma slh_fors_secret_table pp keys a i :
  shrincs_slh_fors_secret shrincs_slh_table pp keys a i =
  slh_fors_secret keys a i.
Proof. by []. Qed.

Definition slh_fors_leaf_call (keys : shrincs_slh_secret_table) (j : nat) :
    tcr_call :=
  let a := slh_fors_inst (j %/ slh_fors_span) in
  let i := j %% slh_fors_span in
  hcall_trace (shrincs_slh_fors_address a 0 i) [:: slh_fors_secret keys a i].

Definition slh_fors_leaf_calls (keys : shrincs_slh_secret_table) :
    seq tcr_call :=
  [seq slh_fors_leaf_call keys j
    | j <- iota 0 (slh_fors_instance_count * slh_fors_span)].

Lemma size_slh_fors_leaf_calls keys :
  size (slh_fors_leaf_calls keys) = slh_fors_instance_count * slh_fors_span.
Proof. by rewrite /slh_fors_leaf_calls size_map size_iota. Qed.

Lemma slh_fors_span_gt0 : 0 < slh_fors_span.
Proof.
rewrite /slh_fors_span muln_gt0.
by rewrite expn_gt0.
Qed.

Lemma slh_fors_leaf_call_tweak keys j :
  (slh_fors_leaf_call keys j).1 =
  slh_fors_tweak (slh_fors_inst (j %/ slh_fors_span)) 0 (j %% slh_fors_span).
Proof. by []. Qed.

Lemma slh_fors_leaf_call_class keys j :
  slh_fors_leaf_class (slh_fors_leaf_call keys j).1.
Proof.
rewrite slh_fors_leaf_call_tweak.
exact: slh_fors_leaf_tweak_class.
Qed.

Lemma class_calls_slh_fors_leaf keys :
  class_calls slh_fors_leaf_class (slh_fors_leaf_calls keys) =
  slh_fors_leaf_calls keys.
Proof.
rewrite /class_calls.
apply/all_filterP.
rewrite /slh_fors_leaf_calls all_map.
apply/allP => j _ /=.
exact: slh_fors_leaf_call_class.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The universe: one program that queries every leaf call *)

Definition slh_fors_leaf_prog (cls : tweak -> bool)
    (keys : shrincs_slh_secret_table) (j : nat) : raw_code (bytes 16) :=
  let a := slh_fors_inst (j %/ slh_fors_span) in
  let i := j %% slh_fors_span in
  hcall cls (shrincs_slh_fors_address a 0 i) [:: slh_fors_secret keys a i].

Definition slh_fors_leaf_univ (cls : tweak -> bool)
    (keys : shrincs_slh_secret_table) : raw_code 'unit :=
  _ ← mapM (slh_fors_leaf_prog cls keys)
    (iota 0 (slh_fors_instance_count * slh_fors_span)) ;;
  ret tt.

Lemma slh_fors_leaf_tag a i :
  slh_hash_tag (shrincs_slh_fors_address a 0 i).
Proof. by []. Qed.

Lemma kprog_slh_fors_leaf_univ cls p keys :
  kprog cls p (slh_fors_leaf_univ cls keys) (fun _ => tt)
    (fun _ => slh_fors_leaf_calls keys).
Proof.
rewrite /slh_fors_leaf_univ.
have hm := kprog_mapM cls p (slh_fors_leaf_prog cls keys)
  (fun j pp => shrincs_slh_sha256_hash pp
    (shrincs_slh_fors_address (slh_fors_inst (j %/ slh_fors_span)) 0
      (j %% slh_fors_span))
    [:: slh_fors_secret keys (slh_fors_inst (j %/ slh_fors_span))
      (j %% slh_fors_span)])
  (fun j _ => [:: slh_fors_leaf_call keys j])
  (iota 0 (slh_fors_instance_count * slh_fors_span))
  (fun j => kprog_hcall cls p _ _ (slh_fors_leaf_tag _ _)).
have hb := @kprog_bind cls p _ _ _ (fun _ => ret tt) _ _ (fun _ _ => tt)
  (fun _ _ => [::]) hm (fun _ => kprog_ret cls p tt).
apply: kprog_conv hb.
- by [].
- move=> pp.
  rewrite cats0 /slh_fors_leaf_calls.
  by elim: (iota _ _) => //= x s ih; rewrite ih.
Qed.

Lemma slh_fors_leaf_univ_valid cls (L : Locations) keys :
  ValidCode L (smtcr.I_SMTCR shrincs_thf) (slh_fors_leaf_univ cls keys).
Proof.
rewrite /slh_fors_leaf_univ.
eapply valid_bind.
- apply: mapM_valid => j.
  exact: hcall_valid.
- move=> _; exact: valid_ret.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Distinct flat indices give distinct tweaks *)

Lemma slh_div_lt_gen j s n : 0 < s -> j < n * s -> j %/ s < n.
Proof. by move=> hs; rewrite ltn_divLR. Qed.

Lemma slh_fors_inst_wf I :
  I < slh_fors_instance_count -> slh_coord_wf (slh_fors_inst I).
Proof.
move=> hI.
rewrite slh_fors_instance_count_eq in hI.
have hq : I %/ 2 ^ slh_xmss_height < 2 ^ 36.
{ apply: slh_div_lt_gen; first exact: expn_gt0.
  exact: hI. }
split.
- by apply/Z.ltb_lt.
- split.
  + apply: (wf_range U64 (2 ^ 36) _ _ hq).
    rewrite Z_of_nat_expn2.
    by apply/Z.leb_le.
  + apply: (wf_range U32 (2 ^ slh_xmss_height) _ _
      (ltn_pmod I (expn_gt0 2 slh_xmss_height))).
    rewrite Z_of_nat_expn2.
    by apply/Z.leb_le.
Qed.

Lemma slh_fors_span_wf i : i < slh_fors_span -> (Z.of_nat i < wbase U32)%Z.
Proof.
move=> hi.
apply: (wf_range U32 slh_fors_span _ _ hi).
rewrite /slh_fors_span Znat.Nat2Z.inj_mul Z_of_nat_expn2.
by apply/Z.leb_le.
Qed.

Lemma slh_fors_inst_inj I I' :
  slh_fors_inst I = slh_fors_inst I' -> I = I'.
Proof.
move=> he.
have h1 : I %/ 2 ^ slh_xmss_height = I' %/ 2 ^ slh_xmss_height
  := congr1 (fun x : shrincs_slh_coord => x.1.2) he.
have h2 : I %% 2 ^ slh_xmss_height = I' %% 2 ^ slh_xmss_height
  := congr1 (fun x : shrincs_slh_coord => x.2) he.
by rewrite (divn_eq I (2 ^ slh_xmss_height)) h1 h2 -(divn_eq I' (2 ^ slh_xmss_height)).
Qed.

Lemma slh_fors_leaf_call_inj keys j j' :
  j < slh_fors_instance_count * slh_fors_span ->
  j' < slh_fors_instance_count * slh_fors_span ->
  (slh_fors_leaf_call keys j).1 = (slh_fors_leaf_call keys j').1 -> j = j'.
Proof.
move=> hj hj' he.
have hs := slh_fors_span_gt0.
have hI := slh_div_lt_gen _ _ _ hs hj.
have hI' := slh_div_lt_gen _ _ _ hs hj'.
have [h1 [h2 h3]] := slh_fors_inst_wf _ hI.
have [h1' [h2' h3']] := slh_fors_inst_wf _ hI'.
have hi := slh_fors_span_wf _ (ltn_pmod j hs).
have hi' := slh_fors_span_wf _ (ltn_pmod j' hs).
have h0 : (Z.of_nat 0 < wbase U32)%Z by apply/Z.ltb_lt.
have he' : slh_fors_tweak (slh_fors_inst (j %/ slh_fors_span)) 0
    (j %% slh_fors_span) =
  slh_fors_tweak (slh_fors_inst (j' %/ slh_fors_span)) 0
    (j' %% slh_fors_span) := he.
have hh := slh_fors_tweak_inj _ _ _ _ _ _ h1 h2 h3 h1' h2' h3' h0 h0 hi hi' he'.
have eI : j %/ slh_fors_span = j' %/ slh_fors_span
  := slh_fors_inst_inj _ _ (congr1 (fun x => x.1.1) hh).
have ei : j %% slh_fors_span = j' %% slh_fors_span
  := congr1 (fun x => x.2) hh.
by rewrite (divn_eq j slh_fors_span) eI ei -(divn_eq j' slh_fors_span).
Qed.

Lemma slh_uniq_map_iota (T : eqType) (f : nat -> T) n :
  (forall j j', j < n -> j' < n -> f j = f j' -> j = j') ->
  uniq [seq f j | j <- iota 0 n].
Proof.
move=> hinj.
rewrite map_inj_in_uniq; last exact: iota_uniq.
move=> j j' hj hj'.
apply: hinj.
- by move: hj; rewrite mem_iota add0n => /andP[].
- by move: hj'; rewrite mem_iota add0n => /andP[].
Qed.

Lemma slh_unzip1_map (h : nat -> tcr_call) (l : seq nat) :
  unzip1 [seq h j | j <- l] = [seq (h j).1 | j <- l].
Proof. by rewrite /unzip1 -map_comp. Qed.

Lemma slh_fors_leaf_calls_uniq keys : uniq (unzip1 (slh_fors_leaf_calls keys)).
Proof.
rewrite /slh_fors_leaf_calls slh_unzip1_map.
apply: slh_uniq_map_iota.
move=> j j' hj hj' he.
exact: slh_fors_leaf_call_inj he.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The witness: the first forged secret with the honest leaf image *)

Definition slh_fors_leaf_flat (a : shrincs_slh_coord) (index : nat) : nat :=
  (a.1.2 * 2 ^ slh_xmss_height + a.2) * slh_fors_span + index.

Definition slh_fors_leaf_wit (keys : shrincs_slh_secret_table)
    (pk : Bytes 16 * Bytes 16) (cm : seq UInt8 * seq UInt8)
    (signature : seq UInt8) : option (nat * tcr_msg) :=
  match slh_fors_parse pk cm signature with
  | None => None
  | Some (a, indices, fs) =>
      match [pick j : 'I_slh_fors_count |
          let index := shrincs_slh_fors_index indices j in
          let s' : bytes 16 := (tnth fs j).1 in
          (s' != slh_fors_secret keys a index) &&
          (shrincs_slh_sha256_hash pk.1
             (shrincs_slh_fors_address a 0 index) [:: s'] ==
           shrincs_slh_fors_leaf shrincs_slh_table pk.1 keys a index)] with
      | None => None
      | Some j =>
          let index := shrincs_slh_fors_index indices j in
          Some (slh_fors_leaf_flat a index,
            slh_th_message (shrincs_slh_fors_address a 0 index)
              [:: (tnth fs j).1])
      end
  end.

Lemma slh_fors_inst_flat (a : shrincs_slh_coord) :
  a.1.1 = 0 -> a.2 < 2 ^ slh_xmss_height ->
  slh_fors_inst (a.1.2 * 2 ^ slh_xmss_height + a.2) = a.
Proof.
case: a => [[l t] k] /= hl hk.
rewrite /slh_fors_inst.
rewrite divnMDl ?expn_gt0 // (divn_small hk) addn0.
rewrite modnMDl (modn_small hk).
by rewrite hl.
Qed.

Lemma slh_fors_leaf_call_at keys (a : shrincs_slh_coord) index :
  a.1.1 = 0 -> a.2 < 2 ^ slh_xmss_height -> index < slh_fors_span ->
  slh_fors_leaf_call keys (slh_fors_leaf_flat a index) =
  hcall_trace (shrincs_slh_fors_address a 0 index)
    [:: slh_fors_secret keys a index].
Proof.
move=> hl hk hi.
have hs := slh_fors_span_gt0.
have hd : slh_fors_leaf_flat a index %/ slh_fors_span =
    a.1.2 * 2 ^ slh_xmss_height + a.2.
{ by rewrite /slh_fors_leaf_flat divnMDl // (divn_small hi) addn0. }
have hm : slh_fors_leaf_flat a index %% slh_fors_span = index.
{ by rewrite /slh_fors_leaf_flat modnMDl (modn_small hi). }
rewrite /slh_fors_leaf_call hd hm.
by rewrite (slh_fors_inst_flat a hl hk).
Qed.

Lemma slh_qnth_map_iota {T : Type} (f : nat -> T) n j :
  j < n -> qnth [seq f i | i <- iota 0 n] j = Some (f j).
Proof.
move=> hj.
rewrite /qnth -map_drop drop_iota add0n.
have -> : n - j = (n - j).-1.+1 by rewrite prednK // subn_gt0.
by [].
Qed.

Lemma slh_fors_leaf_target keys j :
  j < slh_fors_instance_count * slh_fors_span ->
  qnth (class_calls slh_fors_leaf_class (slh_fors_leaf_calls keys)) j =
  Some (slh_fors_leaf_call keys j).
Proof.
move=> hj.
rewrite class_calls_slh_fors_leaf.
exact: slh_qnth_map_iota.
Qed.

Lemma slh_idx_lt_gen (x y A B : nat) : x < A -> y < B -> x * B + y < A * B.
Proof.
move=> hx hy.
apply: leq_trans (_ : x.+1 * B <= A * B).
- by rewrite mulSn addnC ltn_add2r.
- by apply: leq_mul.
Qed.

Lemma slh_fors_leaf_flat_lt (a : shrincs_slh_coord) index :
  a.1.2 < 2 ^ 36 -> a.2 < 2 ^ slh_xmss_height -> index < slh_fors_span ->
  slh_fors_leaf_flat a index < slh_fors_instance_count * slh_fors_span.
Proof.
move=> h1 h2 h3.
rewrite /slh_fors_leaf_flat slh_fors_instance_count_eq.
apply: slh_idx_lt_gen h3.
exact: slh_idx_lt_gen h1 h2.
Qed.

Lemma slh_fors_index_lt (indices : shrincs_slh_fors_indices)
    (j : 'I_slh_fors_count) :
  shrincs_slh_fors_index indices j < slh_fors_span.
Proof.
rewrite /shrincs_slh_fors_index /slh_fors_span.
apply: slh_idx_lt_gen (ltn_ord j) (ltn_ord (tnth indices j)).
Qed.

Lemma slh_fors_leaf_wit_sound keys pk cm signature j m :
  slh_fors_leaf_wit keys pk cm signature = Some (j, m) ->
  exists t m0,
    [/\ qnth (class_calls slh_fors_leaf_class (slh_fors_leaf_calls keys)) j =
          Some (t, m0),
        m != m0 & Th pk.1 t m = Th pk.1 t m0].
Proof.
rewrite /slh_fors_leaf_wit.
case hp: (slh_fors_parse pk cm signature) => [[[a idx] fs]|] //.
case: pickP => [jj /andP[hne /eqP hh]|] //.
move=> [<- <-].
have [ha0 [ha1 ha2]] := slh_fors_parse_range _ _ _ _ _ _ hp.
set index := shrincs_slh_fors_index idx jj.
have hi : index < slh_fors_span := slh_fors_index_lt idx jj.
have ha2' : a.2 < 2 ^ slh_xmss_height := ha2.
have hfl : slh_fors_leaf_flat a index <
    slh_fors_instance_count * slh_fors_span
  := slh_fors_leaf_flat_lt _ _ ha1 ha2' hi.
rewrite (slh_fors_leaf_target _ _ hfl).
rewrite (slh_fors_leaf_call_at keys a index ha0 ha2' hi).
eexists; eexists; split; first reflexivity.
- rewrite /slh_th_message /=.
  apply/negP => /eqP e.
  move/negP: hne; apply.
  by apply/eqP; exact: val_inj e.
- have e1 := shrincs_slh_sha256_hash_Th pk.1
    (shrincs_slh_fors_address a 0 index) [:: (tnth fs jj).1]
    (slh_fors_leaf_tag a index).
  have e2 := shrincs_slh_sha256_hash_Th pk.1
    (shrincs_slh_fors_address a 0 index) [:: slh_fors_secret keys a index]
    (slh_fors_leaf_tag a index).
  have el : shrincs_slh_fors_leaf shrincs_slh_table pk.1 keys a index =
      shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_address a 0 index)
        [:: slh_fors_secret keys a index] := erefl.
  exact: etrans (esym e1) (etrans hh (etrans el e2)).
Qed.

(* ------------------------------------------------------------------ *)
(** ** The hop *)

Definition slh_fors_leaf_hop : slh_tcr_hop :=
  {| hop_cls := slh_fors_leaf_class;
     hop_p := slh_fors_instance_count * slh_fors_span;
     hop_pin := slh_fors_roots_tweak (0, 0, 0);
     hop_calls := fun _ keys => slh_fors_leaf_calls keys;
     hop_univ := fun keys => slh_fors_leaf_univ slh_fors_leaf_class keys;
     hop_wit := slh_fors_leaf_wit |}.

Lemma slh_fors_leaf_hop_ok : slh_tcr_hop_ok slh_fors_leaf_hop.
Proof.
constructor.
- move=> L keys.
  exact: slh_fors_leaf_univ_valid.
- move=> keys.
  exact: kprog_slh_fors_leaf_univ.
- by [].
- move=> pp keys.
  rewrite /hop_targets /= class_calls_slh_fors_leaf.
  exact: slh_fors_leaf_calls_uniq.
- move=> pp keys.
  rewrite /hop_targets /= class_calls_slh_fors_leaf size_slh_fors_leaf_calls.
  exact: leqnn.
- move=> keys pk cm sg j m _ _ _.
  exact: slh_fors_leaf_wit_sound.
Qed.
