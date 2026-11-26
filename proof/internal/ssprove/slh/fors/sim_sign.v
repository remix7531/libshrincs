(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_sign

    The model signature of the ideal stateless endpoint, computed without
    the FORS secrets that the signature does not reveal. The hypertree part
    reads only the WOTS entries of the key table, and the FORS part reads the
    revealed secrets and the leaf images. The simulator of the OpenPRE
    argument signs this way. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss model.fors model.hypertree
  model.signature bridge.model bridge.table games hypertree.forgery
  fors.leaf_hop fors.sim_keys.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope nat_scope.

(* ------------------------------------------------------------------ *)
(** ** The hypertree part reads only the WOTS secrets *)

Section HypertreeExt.
Context (pp : bytes 16) (sk1 sk2 : shrincs_slh_secret_table)
  (hS : shrincs_slh_wots_secrets shrincs_slh_table pp sk1 =
    shrincs_slh_wots_secrets shrincs_slh_table pp sk2).

Lemma slh_layers_sign_ext count layer index message :
  shrincs_slh_layers_sign shrincs_slh_table count pp sk1 layer index message =
  shrincs_slh_layers_sign shrincs_slh_table count pp sk2 layer index message.
Proof.
elim: count layer index message => [|count ih] layer index message.
- by [].
- rewrite /=.
  rewrite /shrincs_slh_xmss_sign /shrincs_slh_xmss_auth /shrincs_slh_xmss_leaf hS.
  by rewrite ih.
Qed.

Lemma slh_hypertree_sign_ext index message :
  shrincs_slh_hypertree_sign shrincs_slh_table pp sk1 index message =
  shrincs_slh_hypertree_sign shrincs_slh_table pp sk2 index message.
Proof.
apply: val_inj.
exact: (slh_layers_sign_ext _ _ _ _).
Qed.

End HypertreeExt.

(* ------------------------------------------------------------------ *)
(** ** The FORS part reads the revealed secrets and the leaf images *)

Definition slh_sim_fors_sign (pp : bytes 16) (lf : nat -> bytes 16)
    (ss : seq (bytes 16)) (a : shrincs_slh_coord)
    (indices : shrincs_slh_fors_indices) :
    shrincs_slh_fors_signature shrincs_slh_table :=
  [tuple let index := shrincs_slh_fors_index indices j in
    (nth (zeros 16) ss j,
     (Tuple (introT eqP (shrincs_slh_auth_length lf
        (shrincs_slh_fors_hash shrincs_slh_table pp a) slh_fors_height index))
       : slh_fors_height.-tuple (bytes 16)))
    | j < slh_fors_count].

Lemma slh_sim_fors_sign_eq pp (keys : shrincs_slh_secret_table)
    (a : shrincs_slh_coord) indices lf ss :
  (forall i, lf i = shrincs_slh_fors_leaf shrincs_slh_table pp keys a i) ->
  (forall j : 'I_slh_fors_count,
    nth (zeros 16) ss j =
    shrincs_slh_fors_secret shrincs_slh_table pp keys a
      (shrincs_slh_fors_index indices j)) ->
  slh_sim_fors_sign pp lf ss a indices =
  shrincs_slh_fors_sign shrincs_slh_table pp keys a indices.
Proof.
move=> hl hs.
have hf : lf = shrincs_slh_fors_leaf shrincs_slh_table pp keys a.
{ by apply: boolp.funext. }
apply: eq_from_tnth => j.
rewrite !tnth_mktuple /=.
congr (_, _).
- exact: hs.
- apply: val_inj.
  by rewrite /= hf.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The whole signature *)

Definition slh_sign_coord (R : bytes 16) (pk : slh_public_key)
    (cm : slh_message) : shrincs_slh_coord :=
  let: (_, tree, leaf) :=
    slh_dsa_digest_message R pk.1 pk.2 (slh_frame cm) in
  (0, Z.to_nat (wunsigned tree), Z.to_nat (wunsigned leaf)).

Definition slh_sign_indices (R : bytes 16) (pk : slh_public_key)
    (cm : slh_message) : shrincs_slh_fors_indices :=
  let: (md, _, _) := slh_dsa_digest_message R pk.1 pk.2 (slh_frame cm) in
  shrincs_slh_sha256_fors_indices md.

(** The signature from the WOTS part of the table, the leaf images of the
    signing instance and the ten revealed secrets. *)
Definition slh_sim_sign (W : shrincs_slh_secret_table)
    (lf : shrincs_slh_coord -> nat -> bytes 16) (ss : seq (bytes 16))
    (pk : slh_public_key) (cm : slh_message) (R : bytes 16) : slh_signature :=
  let a := slh_sign_coord R pk cm in
  let indices := slh_sign_indices R pk cm in
  let fs := slh_sim_fors_sign pk.1 (lf a) ss a indices in
  let node := shrincs_slh_fors_recover shrincs_slh_table pk.1 a indices fs in
  let hs := shrincs_slh_hypertree_sign shrincs_slh_table pk.1 W
    (a.1.2 * 2 ^ slh_xmss_height + a.2) node in
  R ++ shrincs_slh_encode_fors fs ++ shrincs_slh_encode_hypertree hs.

Lemma slh_sim_sign_correct keys W pk cm R lf ss :
  shrincs_slh_wots_secrets shrincs_slh_table pk.1 keys =
  shrincs_slh_wots_secrets shrincs_slh_table pk.1 W ->
  (forall i, lf (slh_sign_coord R pk cm) i =
    shrincs_slh_fors_leaf shrincs_slh_table pk.1 keys (slh_sign_coord R pk cm) i) ->
  (forall j : 'I_slh_fors_count,
    nth (zeros 16) ss j =
    shrincs_slh_fors_secret shrincs_slh_table pk.1 keys (slh_sign_coord R pk cm)
      (shrincs_slh_fors_index (slh_sign_indices R pk cm) j)) ->
  slh_model_sign keys pk cm R = slh_sim_sign W lf ss pk cm R.
Proof.
move=> hw hl hs.
have hfs := slh_sim_fors_sign_eq pk.1 keys _ _ _ _ hl hs.
rewrite /slh_sign_coord /slh_sign_indices in hfs.
move: hfs.
rewrite /slh_model_sign /slh_sim_sign /slh_sign_coord /slh_sign_indices.
case: (slh_dsa_digest_message R pk.1 pk.2 (slh_frame cm)) => [[md tree] leaf].
cbv zeta iota beta => hfs.
rewrite hfs.
rewrite (slh_hypertree_sign_ext pk.1 keys W hw).
reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The signing instance and the revealed slots *)

Definition slh_sign_inst (R : bytes 16) (pk : slh_public_key)
    (cm : slh_message) : nat :=
  (slh_sign_coord R pk cm).1.2 * 2 ^ slh_xmss_height +
  (slh_sign_coord R pk cm).2.

Lemma slh_sign_coord_inst R pk cm :
  slh_sign_inst R pk cm < slh_fors_instance_count /\
  slh_sign_coord R pk cm = slh_fors_inst (slh_sign_inst R pk cm).
Proof.
rewrite /slh_sign_inst /slh_sign_coord.
case hd: (slh_dsa_digest_message R pk.1 pk.2 (slh_frame cm)) => [[md tree] leaf].
have [htr hlf] := shrincs_slh_digest_ranges hd.
have ht36 : Z.to_nat (wunsigned tree) < expn 2 36.
{ apply: shrincs_slh_Z_to_nat_lt.
  by change (Z.of_nat 36) with 36%Z. }
have hl9 : Z.to_nat (wunsigned leaf) < expn 2 9.
{ apply: shrincs_slh_Z_to_nat_lt.
  by change (Z.of_nat 9) with 9%Z. }
split.
- rewrite slh_fors_instance_count_eq /=.
  exact: slh_idx_lt_gen ht36 hl9.
- rewrite /=.
  by rewrite (slh_fors_inst_flat (0, Z.to_nat (wunsigned tree),
    Z.to_nat (wunsigned leaf))).
Qed.

(** The flat slots of the ten leaves that a signature reveals. *)
Definition slh_sign_slots (R : bytes 16) (pk : slh_public_key)
    (cm : slh_message) : seq nat :=
  [seq slh_sign_inst R pk cm * slh_fors_span +
       shrincs_slh_fors_index (slh_sign_indices R pk cm) j
    | j <- enum 'I_slh_fors_count].

(** The leaf images of the simulator: the committed images inside the span of
    an instance, the image of the zero secret outside it. *)
Definition slh_sim_leaf (pp : bytes 16) (ys : seq (bytes 16))
    (a : shrincs_slh_coord) (i : nat) : bytes 16 :=
  if i < slh_fors_span then
    nth (zeros 16) ys ((a.1.2 * 2 ^ slh_xmss_height + a.2) * slh_fors_span + i)
  else
    shrincs_slh_sha256_hash pp (shrincs_slh_fors_address a 0 i) [:: zeros 16].

Lemma slh_fors_inst_index I :
  (slh_fors_inst I).1.2 * 2 ^ slh_xmss_height + (slh_fors_inst I).2 = I.
Proof.
by rewrite /slh_fors_inst /= -(divn_eq I (2 ^ slh_xmss_height)).
Qed.

Lemma slh_sim_leaf_ok pp kW xs ys I i :
  size kW = size slh_wots_sched -> size xs = size slh_fors_sched ->
  I < slh_fors_instance_count ->
  (forall j, j < slh_fors_instance_count * slh_fors_span ->
    nth (zeros 16) ys j =
    shrincs_slh_sha256_hash pp
      (shrincs_slh_fors_address (slh_fors_inst (j %/ slh_fors_span)) 0
        (j %% slh_fors_span)) [:: nth (zeros 16) xs j]) ->
  slh_sim_leaf pp ys (slh_fors_inst I) i =
  shrincs_slh_fors_leaf shrincs_slh_table pp (slh_keys kW xs)
    (slh_fors_inst I) i.
Proof.
move=> hkw hxs hI hys.
have hs := slh_fors_span_gt0.
rewrite /slh_sim_leaf slh_fors_inst_index.
rewrite /shrincs_slh_fors_leaf /=.
case hi: (i < slh_fors_span).
- have hj : I * slh_fors_span + i < slh_fors_instance_count * slh_fors_span.
  { exact: slh_idx_lt_gen hI hi. }
  have hd : (I * slh_fors_span + i) %/ slh_fors_span = I.
  { by rewrite divnMDl // (divn_small hi) addn0. }
  have hm : (I * slh_fors_span + i) %% slh_fors_span = i.
  { by rewrite modnMDl (modn_small hi). }
  have := hys _ hj.
  rewrite hd hm => ->.
  rewrite -(slh_keys_fors_secret kW xs I i hkw hxs hI hi).
  by [].
- have hout : slh_fors_span <= i by rewrite leqNgt hi.
  have := slh_keys_fors_secret_out kW xs I i hkw hout.
  rewrite /slh_fors_secret => ->.
  by [].
Qed.

Local Opaque slh_wots_sched slh_fors_sched.

(** The signature of the endpoint at the filled table is the simulated
    signature from the WOTS table, the committed leaf images and the secrets
    of the revealed slots. *)
Lemma slh_sim_sign_keys kW xs ys pk cm R :
  size kW = size slh_wots_sched -> size xs = size slh_fors_sched ->
  (forall j, j < slh_fors_instance_count * slh_fors_span ->
    nth (zeros 16) ys j =
    shrincs_slh_sha256_hash pk.1
      (shrincs_slh_fors_address (slh_fors_inst (j %/ slh_fors_span)) 0
        (j %% slh_fors_span)) [:: nth (zeros 16) xs j]) ->
  slh_model_sign (slh_keys kW xs) pk cm R =
  slh_sim_sign (slh_fill slh_wots_sched kW) (slh_sim_leaf pk.1 ys)
    [seq nth (zeros 16) xs s | s <- slh_sign_slots R pk cm] pk cm R.
Proof.
move=> hkw hxs hys.
have [hI hc] := slh_sign_coord_inst R pk cm.
apply: slh_sim_sign_correct.
- apply: boolp.funext => a.
  apply: eq_from_tnth => i.
  rewrite !tnth_mktuple.
  rewrite /slh_keys.
  have hn : shrincs_slh_wots_prf_address a i \notin slh_fors_sched.
  { apply/negP => hf.
    have := slh_fors_sched_tag _ hf.
    by []. }
  cbv [slh_prf shrincs_slh_table].
  rewrite (slh_fill_cat_left _ _ _ _ _ (esym hkw) hn).
  reflexivity.
- move=> i.
  rewrite hc.
  exact: slh_sim_leaf_ok hkw hxs hI hys.
- move=> j.
  rewrite /slh_sign_slots.
  rewrite -map_comp.
  rewrite (nth_map j) ?size_enum_ord ?ltn_ord //.
  rewrite nth_ord_enum.
  rewrite hc /shrincs_slh_fors_secret.
  have h := slh_keys_fors_secret kW xs (slh_sign_inst R pk cm)
    (shrincs_slh_fors_index (slh_sign_indices R pk cm) j) hkw hxs hI
    (slh_fors_index_lt _ j).
  exact: (esym h).
Qed.
