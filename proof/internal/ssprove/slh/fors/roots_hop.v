(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.roots_hop

    The FORS root-list compression hop (q5). The class is the roots class.
    The universe computes every FORS forest of the virtual hypertree and
    queries the compression of its ten roots; the witness of an accepted
    forgery is the recovered root list when it differs from the honest one
    yet compresses to the same value. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.fors bridge.model bridge.table games fors.classes wots.classes
  wots.universe fors.leaf_hop fors.parse fors.roots fors.universe.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service kprog
  th_form filter hop.
From Stdlib Require Import BinInt.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_fors_instance_count.

Definition slh_fors_inst_index (a : shrincs_slh_coord) : nat :=
  a.1.2 * 2 ^ slh_xmss_height + a.2.

Lemma slh_fors_roots_tweak_inj a a' :
  (Z.of_nat a.1.1 < wbase U8)%Z -> (Z.of_nat a.1.2 < wbase U64)%Z ->
  (Z.of_nat a.2 < wbase U32)%Z ->
  (Z.of_nat a'.1.1 < wbase U8)%Z -> (Z.of_nat a'.1.2 < wbase U64)%Z ->
  (Z.of_nat a'.2 < wbase U32)%Z ->
  slh_fors_roots_tweak a = slh_fors_roots_tweak a' -> a = a'.
Proof.
case: a => [[l t] k]; case: a' => [[l' t'] k'] /=.
move=> hl ht hk hl' ht' hk' he.
rewrite /slh_fors_roots_tweak /tweak_of /= in he.
have el : uint U8 l = uint U8 l' := congr1 (fun x : tweak => x.1.1.1.1.1) he.
have et : uint U64 t = uint U64 t' := congr1 (fun x : tweak => x.1.1.1.1.2) he.
have ek : uint U32 k = uint U32 k' := congr1 (fun x : tweak => x.1.1.2) he.
by rewrite (@slh_fors_uint_inj _ _ _ hl hl' el)
  (@slh_fors_uint_inj _ _ _ ht ht' et) (@slh_fors_uint_inj _ _ _ hk hk' ek).
Qed.

Lemma slh_fors_roots_calls_uniq pp keys :
  uniq (unzip1 [seq slh_fors_roots_call pp keys (slh_fors_inst n)
    | n <- iota 0 slh_fors_instance_count]).
Proof.
rewrite slh_unzip1_map.
apply: slh_uniq_map_iota.
move=> n n' hn hn' he.
have [h1 [h2 h3]] := slh_fors_inst_wf _ hn.
have [h1' [h2' h3']] := slh_fors_inst_wf _ hn'.
have he' : slh_fors_roots_tweak (slh_fors_inst n) =
  slh_fors_roots_tweak (slh_fors_inst n') := he.
exact: slh_fors_inst_inj _ _
  (slh_fors_roots_tweak_inj _ _ h1 h2 h3 h1' h2' h3' he').
Qed.

(* ------------------------------------------------------------------ *)
(** ** The witness: the recovered roots when they collide with the honest ones *)

Definition slh_fors_roots_wit (keys : shrincs_slh_secret_table)
    (pk : Bytes 16 * Bytes 16) (cm : seq UInt8 * seq UInt8)
    (signature : seq UInt8) : option (nat * tcr_msg) :=
  match slh_fors_parse pk cm signature with
  | None => None
  | Some (a, indices, fs) =>
      let rec := slh_fors_recovered_roots shrincs_slh_table pk.1 a indices fs in
      let hon := slh_fors_honest_roots shrincs_slh_table pk.1 keys a in
      if (rec != hon) &&
          (shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_roots_address a) rec ==
           shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_roots_address a) hon)
      then Some (slh_fors_inst_index a, flatten [seq tval r | r <- rec])
      else None
  end.

Lemma slh_iota_tuple {T : Type} (f : nat -> T) n :
  [seq f j | j <- iota 0 n] = ([tuple f j | j < n] : seq T).
Proof.
rewrite -val_enum_ord -map_comp.
by [].
Qed.

Lemma slh_fors_roots_val_honest pp keys a :
  slh_fors_roots_val pp keys a =
  (slh_fors_honest_roots shrincs_slh_table pp keys a : seq (bytes 16)).
Proof.
exact: (slh_iota_tuple (fun j => slh_fors_node_val pp keys a slh_fors_height j)
  slh_fors_count).
Qed.

Lemma slh_th_message_roots a (rv : seq (bytes 16)) :
  size rv = 10 ->
  slh_th_message (shrincs_slh_fors_roots_address a) rv =
  flatten [seq tval r | r <- rv].
Proof.
move=> hs.
have hsz : size (flatten [seq tval r | r <- rv]) = SPHX_FORS_COUNT * 16.
{ rewrite size_flatten /shape -map_comp.
  have -> : [seq size (tval r) | r <- rv] = nseq (size rv) 16.
  { elim: rv {hs} => [|r rs ih] //=.
    by rewrite size_tuple ih. }
  rewrite sumn_nseq hs.
  by []. }
rewrite /slh_th_message /shrincs_slh_fors_roots_address
  /shrincs_slh_address_of /=.
rewrite /slice.
change ([seq nth (uint U8 0) (flatten [seq tval r | r <- rv]) i
  | i <- iota 0 (SPHX_FORS_COUNT * 16)] = flatten [seq tval r | r <- rv]).
rewrite (map_nth_iota0 (uint U8 0) (eq_leq (esym hsz))).
by rewrite -hsz take_size.
Qed.

Lemma slh_roots_flatten_ne (rec hon : slh_fors_count.-tuple (bytes 16)) :
  rec != hon ->
  flatten [seq tval r | r <- (rec : seq (bytes 16))] !=
  flatten [seq tval r | r <- (hon : seq (bytes 16))].
Proof.
move=> hne.
apply/negP => /eqP e.
move/negP: hne; apply.
apply/eqP; apply: val_inj.
exact: slh_flatten_tval_inj e.
Qed.

Lemma slh_fors_roots_wit_sound keys pk cm signature j m :
  slh_fors_roots_wit keys pk cm signature = Some (j, m) ->
  exists t m0,
    [/\ qnth (class_calls slh_fors_roots_class
                (slh_fors_forest_trace pk.1 keys)) j = Some (t, m0),
        m != m0 & Th pk.1 t m = Th pk.1 t m0].
Proof.
rewrite /slh_fors_roots_wit.
case hp: (slh_fors_parse pk cm signature) => [[[a idx] fs]|] //.
case hc: ((_ != _) && _) => //.
move=> [<- <-].
have [ha0 [ha1 ha2]] := slh_fors_parse_range _ _ _ _ _ _ hp.
have ha2' : a.2 < 2 ^ slh_xmss_height := ha2.
have hlt : slh_fors_inst_index a < slh_fors_instance_count.
{ rewrite slh_fors_instance_count_eq.
  exact: slh_idx_lt_gen ha1 ha2'. }
rewrite /slh_fors_forest_trace slh_fors_forest_roots.
rewrite (slh_qnth_map_iota
  (fun n => slh_fors_roots_call pk.1 keys (slh_fors_inst n)) _ _ hlt).
rewrite /slh_fors_inst_index (slh_fors_inst_flat a ha0 ha2').
eexists; eexists; split; first reflexivity.
all: case/andP: hc => hne hh.
all: have hsz : size (slh_fors_roots_val pk.1 keys a) = 10
  by rewrite /slh_fors_roots_val size_map size_iota.
all: rewrite (slh_th_message_roots a _ hsz) slh_fors_roots_val_honest.
- exact: slh_roots_flatten_ne _ _ hne.
- have e1 := shrincs_slh_sha256_hash_Th pk.1
    (shrincs_slh_fors_roots_address a)
    (slh_fors_recovered_roots shrincs_slh_table pk.1 a idx fs : seq (bytes 16))
    (slh_fors_tag a 0 0).
  have e2 := shrincs_slh_sha256_hash_Th pk.1
    (shrincs_slh_fors_roots_address a)
    (slh_fors_honest_roots shrincs_slh_table pk.1 keys a : seq (bytes 16))
    (slh_fors_tag a 0 0).
  rewrite (slh_th_message_roots a _ (size_tuple _)) in e1.
  rewrite (slh_th_message_roots a _ (size_tuple _)) in e2.
  exact: etrans (esym e1) (etrans (elimT eqP hh) e2).
Qed.

(* ------------------------------------------------------------------ *)
(** ** The hop *)

Definition slh_fors_roots_hop : slh_tcr_hop :=
  {| hop_cls := slh_fors_roots_class;
     hop_p := slh_fors_instance_count;
     hop_pin := slh_fors_tweak (0, 0, 0) 0 0;
     hop_calls := fun pp keys => slh_fors_forest_trace pp keys;
     hop_univ := fun keys => slh_fors_forest_prog slh_fors_roots_class keys;
     hop_wit := slh_fors_roots_wit |}.

Lemma slh_fors_roots_class_calls pp keys :
  class_calls slh_fors_roots_class (slh_fors_forest_trace pp keys) =
  [seq slh_fors_roots_call pp keys (slh_fors_inst n)
    | n <- iota 0 slh_fors_instance_count].
Proof. by rewrite /slh_fors_forest_trace slh_fors_forest_roots. Qed.

Lemma slh_fors_roots_targets pp keys :
  hop_targets slh_fors_roots_hop pp keys =
  [seq slh_fors_roots_call pp keys (slh_fors_inst n)
    | n <- iota 0 slh_fors_instance_count].
Proof.
rewrite /hop_targets.
cbn [hop_cls hop_calls slh_fors_roots_hop].
exact: slh_fors_roots_class_calls.
Qed.

Lemma slh_fors_roots_hop_fresh pp keys :
  uniq (unzip1 (hop_targets slh_fors_roots_hop pp keys)).
Proof.
rewrite slh_fors_roots_targets.
exact: slh_fors_roots_calls_uniq.
Qed.

Lemma slh_fors_roots_hop_budget pp keys :
  size (hop_targets slh_fors_roots_hop pp keys) <=
  hop_p slh_fors_roots_hop.
Proof.
rewrite slh_fors_roots_targets size_map size_iota.
cbn [hop_p slh_fors_roots_hop].
exact: leqnn.
Qed.

Lemma slh_fors_roots_hop_pin : ~~ hop_cls slh_fors_roots_hop (hop_pin slh_fors_roots_hop).
Proof.
cbn [hop_cls hop_pin slh_fors_roots_hop].
rewrite /slh_fors_roots_class /slh_fors_tweak /tweak_of /=.
by [].
Qed.

(** The hop is proved over named constants only: its universe, trace and
    witness stay folded, so no step reduces them. *)
Local Opaque slh_fors_forest_trace slh_fors_forest_prog slh_fors_roots_call
  slh_fors_roots_wit.

Lemma slh_fors_roots_wit_list keys pk cm signature j m :
  slh_fors_roots_wit keys pk cm signature = Some (j, m) ->
  exists t m0,
    [/\ qnth [seq slh_fors_roots_call pk.1 keys (slh_fors_inst n)
                | n <- iota 0 slh_fors_instance_count] j = Some (t, m0),
        m != m0 & Th pk.1 t m = Th pk.1 t m0].
Proof.
move=> hw.
have [t [m0 [h1 h2 h3]]] :=
  slh_fors_roots_wit_sound keys pk cm signature j m hw.
rewrite slh_fors_roots_class_calls in h1.
by exists t, m0.
Qed.

Lemma slh_fors_roots_hop_ok : slh_tcr_hop_ok slh_fors_roots_hop.
Proof.
split.
- move=> L keys.
  exact: (slh_fors_forest_prog_valid slh_fors_roots_class L keys).
- move=> keys.
  exact: (kprog_slh_fors_forest slh_fors_roots_class
    slh_fors_instance_count keys).
- exact: slh_fors_roots_hop_pin.
- move=> pp keys.
  exact: (slh_fors_roots_hop_fresh pp keys).
- move=> pp keys.
  exact: (slh_fors_roots_hop_budget pp keys).
- move=> keys pk cm sg j m hroot hv hver hw.
  rewrite slh_fors_roots_targets.
  exact: (slh_fors_roots_wit_list keys pk cm sg j m hw).
Qed.
