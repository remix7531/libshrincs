(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_keys

    The key table of the ideal stateless endpoint, split into the WOTS part
    and the FORS part of the secret schedule. The FORS part lists every FORS
    secret once, in the order of its flat slot [I * span + i]. Sampling the
    schedule is sampling its two parts independently. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table games fors.leaf_hop.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.

#[local] Opaque expn iota.

(* ------------------------------------------------------------------ *)
(** ** The two halves of the schedule *)

Definition slh_wots_sched : seq shrincs_slh_secret_address :=
  flatten [seq flatten [seq flatten [seq
    [seq shrincs_slh_wots_prf_address (layer, tree, leaf) chain
      | chain <- iota 0 slh_chain_count]
    | leaf <- iota 0 (2 ^ slh_xmss_height)]
    | tree <- iota 0 (2 ^ (slh_xmss_height * (slh_layer_count - layer - 1)))]
    | layer <- iota 0 slh_layer_count].

Definition slh_fors_sched : seq shrincs_slh_secret_address :=
  flatten [seq flatten [seq
    [seq shrincs_slh_fors_prf_address (0, tree, leaf) index
      | index <- iota 0 (slh_fors_count * 2 ^ slh_fors_height)]
    | leaf <- iota 0 (2 ^ slh_xmss_height)]
    | tree <- iota 0 (2 ^ (slh_xmss_height * (slh_layer_count - 1)))].

Lemma slh_secret_schedule_split :
  slh_secret_schedule = slh_wots_sched ++ slh_fors_sched.
Proof.
rewrite /slh_secret_schedule /slh_wots_sched /slh_fors_sched.
exact: erefl.
Qed.

#[local] Transparent iota.

(* ------------------------------------------------------------------ *)
(** ** The FORS half is one list over flat slots *)

Lemma slh_flatten_iota_mul {T : Type} (f : nat -> T) n m :
  flatten [seq [seq f (i * m + k) | k <- iota 0 m] | i <- iota 0 n] =
  [seq f j | j <- iota 0 (n * m)].

Proof.
have gen : forall x, [seq f (i * m + k) | i <- iota x n, k <- iota 0 m] =
    [seq f j | j <- iota (x * m) (n * m)].
{ elim: n => [|n ih] x /=; first by [].
  rewrite mulSn iotaD map_cat ih.
  congr (_ ++ _).
  - by rewrite -(addn0 (x * m)) iotaDl -map_comp addn0.
  - by rewrite mulSn addnC. }
by have := gen 0; rewrite mul0n.
Qed.

(** Two nested blocks are one block over the pair index. Sizes are
    variables here and are instantiated once, folded. *)
Lemma slh_flatten_pairs {T : Type} (a b : nat) (X : nat -> nat -> seq T) :
  0 < b ->
  flatten [seq flatten [seq X t l | l <- iota 0 b] | t <- iota 0 a] =
  flatten [seq X (q %/ b) (q %% b) | q <- iota 0 (a * b)].

Proof.
move=> hb.
have gen : forall x, flatten [seq flatten [seq X t l | l <- iota 0 b] | t <- iota x a] =
    flatten [seq X (q %/ b) (q %% b) | q <- iota (x * b) (a * b)].
{ elim: a => [|a ih] x /=; first by [].
  have ex : x * b + b = x.+1 * b by rewrite mulSn addnC.
  rewrite [a.+1 * b]mulSn iotaD map_cat flatten_cat ex -ih.
  congr (_ ++ _).
  rewrite -(addn0 (x * b)) iotaDl -map_comp.
  congr flatten.
  apply/eq_in_map => l hl.
  rewrite /=.
  move: hl; rewrite mem_iota add0n => /andP [_ hl].
  by rewrite divnMDl // (divn_small hl) addn0 modnMDl (modn_small hl). }
by have := gen 0; rewrite mul0n.
Qed.

(** The schedule shape of the FORS half, over abstract sizes. *)
Lemma slh_sched_flat_gen {A : Type} (a b s : nat) (g : nat -> nat -> nat -> A) :
  0 < b -> 0 < s ->
  flatten [seq flatten [seq [seq g t l i | i <- iota 0 s] | l <- iota 0 b]
    | t <- iota 0 a] =
  [seq g (j %/ s %/ b) (j %/ s %% b) (j %% s) | j <- iota 0 (a * b * s)].

Proof.
move=> hb hs.
transitivity (flatten [seq [seq g (q %/ b) (q %% b) i | i <- iota 0 s] |
  q <- iota 0 (a * b)]).
- exact: (slh_flatten_pairs a b (fun t l => [seq g t l i | i <- iota 0 s]) hb).
- have h := slh_flatten_iota_mul
    (fun j => g (j %/ s %/ b) (j %/ s %% b) (j %% s)) (a * b) s.
  rewrite -h.
  congr flatten.
  apply/eq_in_map => q hq.
  apply/eq_in_map => i hi.
  move: hi; rewrite mem_iota add0n => /andP [_ hi].
  by rewrite /= divnMDl // (divn_small hi) addn0 modnMDl (modn_small hi).
Qed.

Lemma slh_fors_sched_flat :
  slh_fors_sched =
  [seq shrincs_slh_fors_prf_address (slh_fors_inst (j %/ slh_fors_span))
         (j %% slh_fors_span)
    | j <- iota 0 (slh_fors_instance_count * slh_fors_span)].
Proof.
have hb : 0 < 2 ^ slh_xmss_height by exact: expn_gt0.
have hs : 0 < slh_fors_span by exact: slh_fors_span_gt0.
have h := @slh_sched_flat_gen _ (2 ^ (slh_xmss_height * (slh_layer_count - 1)))
  (2 ^ slh_xmss_height) slh_fors_span
  (fun t l i => shrincs_slh_fors_prf_address (0, t, l) i) hb hs.
rewrite /slh_fors_sched.
exact h.
Qed.

Lemma size_slh_fors_sched :
  size slh_fors_sched = slh_fors_instance_count * slh_fors_span.
Proof. by rewrite slh_fors_sched_flat size_map size_iota. Qed.

Lemma shrincs_slh_fors_prf_address_inj a a' i i' :
  shrincs_slh_fors_prf_address a i = shrincs_slh_fors_prf_address a' i' ->
  a = a' /\ i = i'.
Proof.
move=> he.
have [h1 [_ [_ h4]]] := shrincs_slh_address_of_inj _ _ _ _ _ _ _ _ he.
by [].
Qed.

Lemma slh_fors_sched_uniq : uniq slh_fors_sched.
Proof.
rewrite slh_fors_sched_flat.
apply: slh_uniq_map_iota => j j' hj hj' he.
have [hi hm] := shrincs_slh_fors_prf_address_inj _ _ _ _ he.
have eI := slh_fors_inst_inj _ _ hi.
by rewrite (divn_eq j slh_fors_span) eI hm -(divn_eq j' slh_fors_span).
Qed.

(* ------------------------------------------------------------------ *)
(** ** Filling a table from sampled keys *)

Fixpoint slh_fill (l : seq shrincs_slh_secret_address) (ks : seq (bytes 16)) :
    shrincs_slh_secret_table :=
  match l, ks with
  | a :: l', k :: ks' => setm (slh_fill l' ks') a k
  | _, _ => emptym
  end.

Lemma slh_sample_keys_fill l :
  slh_sample_keys l =
  (ks ← sample_seq (dBytes 16) (size l) ;; ret (slh_fill l ks)).
Proof.
elim: l => [|a l ih]; first by [].
cbn [slh_sample_keys sample_seq size slh_fill].
rewrite ih.
rewrite bind_assoc.
congr (bind (dBytes 16) _).
apply: boolp.funext => key.
rewrite !bind_assoc.
congr (bind (sample_seq (dBytes 16) (size l)) _).
Qed.

Lemma slh_fill_notin l ks a : a \notin l -> getm (slh_fill l ks) a = None.
Proof.
elim: l ks => [|b l ih] [|k ks] //=.
rewrite inE negb_or => /andP [hne hn].
rewrite setmE.
rewrite (negbTE hne).
exact: ih.
Qed.

(** An address outside the first block reads the second block alone. *)
Lemma slh_fill_cat_right l1 k1 l2 k2 a :
  size l1 = size k1 -> a \notin l1 ->
  getm (slh_fill (l1 ++ l2) (k1 ++ k2)) a = getm (slh_fill l2 k2) a.
Proof.
elim: l1 k1 => [|b l1 ih] [|k k1] //= hs.
rewrite inE negb_or => /andP [hne hn].
rewrite setmE (negbTE hne).
exact: ih _ (succn_inj hs) hn.
Qed.

(** An address of the first block that the second block does not list reads
    the first block alone. *)
Lemma slh_fill_cat_left l1 k1 l2 k2 a :
  size l1 = size k1 -> a \notin l2 ->
  getm (slh_fill (l1 ++ l2) (k1 ++ k2)) a = getm (slh_fill l1 k1) a.
Proof.
elim: l1 k1 => [|b l1 ih] [|k k1] //= hs hn.
- exact: slh_fill_notin.
- rewrite !setmE.
  case: (a == b) => //.
  exact: ih _ (succn_inj hs) hn.
Qed.

(** A listed address reads its sampled key. *)
Lemma slh_fill_nth l ks j (d : shrincs_slh_secret_address) (d' : bytes 16) :
  uniq l -> size l = size ks -> j < size l ->
  getm (slh_fill l ks) (nth d l j) = Some (nth d' ks j).
Proof.
elim: l ks j => [|b l ih] [|k ks] [|j] //= /andP [hn hu] hs hj.
- by rewrite setmE eqxx.
- rewrite setmE.
  have hne : nth d l j != b.
  { apply/negP => /eqP he.
    move/negP: hn; apply.
    rewrite -he.
    apply: mem_nth.
    by []. }
  rewrite (negbTE hne).
  exact: ih _ _ hu (succn_inj hs) hj.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Tags separate the two halves *)

Lemma slh_wots_sched_tag a : a \in slh_wots_sched -> a.1.1.1.2 = 5.
Proof.
rewrite /slh_wots_sched.
move/flattenP => [l1 /mapP [layer _ ->] h1].
move/flattenP: h1 => [l2 /mapP [tree _ ->] h2].
move/flattenP: h2 => [l3 /mapP [leaf _ ->] h3].
by move/mapP: h3 => [chain _ ->].
Qed.

Lemma slh_fors_sched_tag a : a \in slh_fors_sched -> a.1.1.1.2 = 6.
Proof.
rewrite slh_fors_sched_flat => /mapP [j _ ->].
by [].
Qed.

Lemma slh_fors_not_wots a : a \in slh_fors_sched -> a \notin slh_wots_sched.
Proof.
move=> hf.
apply/negP => hw.
have := slh_fors_sched_tag _ hf.
by rewrite (slh_wots_sched_tag _ hw).
Qed.

(** The table that the sampled keys of the two halves fill. *)
Definition slh_keys (kW xs : seq (bytes 16)) : shrincs_slh_secret_table :=
  slh_fill (slh_wots_sched ++ slh_fors_sched) (kW ++ xs).

Lemma slh_keys_fors_secret kW xs I i :
  size kW = size slh_wots_sched -> size xs = size slh_fors_sched ->
  I < slh_fors_instance_count -> i < slh_fors_span ->
  slh_fors_secret (slh_keys kW xs) (slh_fors_inst I) i =
  nth (zeros 16) xs (I * slh_fors_span + i).
Proof.
move=> hkw hxs hI hi.
have hs := slh_fors_span_gt0.
have hj : I * slh_fors_span + i < size slh_fors_sched.
{ rewrite size_slh_fors_sched.
  exact: slh_idx_lt_gen hI hi. }
have hd : (I * slh_fors_span + i) %/ slh_fors_span = I.
{ by rewrite divnMDl // (divn_small hi) addn0. }
have hm : (I * slh_fors_span + i) %% slh_fors_span = i.
{ by rewrite modnMDl (modn_small hi). }
have hj2 : I * slh_fors_span + i < slh_fors_instance_count * slh_fors_span.
{ by rewrite -size_slh_fors_sched. }
have hnth : nth (0, 0, 0, 0, 0, 0) slh_fors_sched (I * slh_fors_span + i) =
    shrincs_slh_fors_prf_address (slh_fors_inst I) i.
{ rewrite slh_fors_sched_flat (nth_map 0) ?size_iota //.
  by rewrite nth_iota // add0n hd hm. }
rewrite /slh_fors_secret /slh_keys.
rewrite -hnth.
rewrite (slh_fill_cat_right _ _ _ _ _ (esym hkw)).
- exact: (slh_fors_not_wots _ (mem_nth _ hj)).
- rewrite (slh_fill_nth _ _ _ (0, 0, 0, 0, 0, 0) (zeros 16)
    slh_fors_sched_uniq (esym hxs) hj).
  by [].
Qed.

(** Beyond the span of its instance a leaf has no entry and reads zero. *)
Lemma slh_keys_fors_secret_out kW xs I i :
  size kW = size slh_wots_sched ->
  slh_fors_span <= i ->
  slh_fors_secret (slh_keys kW xs) (slh_fors_inst I) i = zeros 16.
Proof.
move=> hkw hi.
have hnot : shrincs_slh_fors_prf_address (slh_fors_inst I) i \notin
    slh_fors_sched.
{ rewrite slh_fors_sched_flat.
  apply/negP => /mapP [j hj he].
  have [_ hm] := shrincs_slh_fors_prf_address_inj _ _ _ _ he.
  have := ltn_pmod j slh_fors_span_gt0.
  by rewrite -hm ltnNge hi. }
have hnw : shrincs_slh_fors_prf_address (slh_fors_inst I) i \notin
    slh_wots_sched.
{ apply/negP => hw.
  have := slh_wots_sched_tag _ hw.
  by []. }
rewrite /slh_fors_secret /slh_keys.
rewrite (slh_fill_cat_right _ _ _ _ _ (esym hkw) hnw).
by rewrite (slh_fill_notin _ _ _ hnot).
Qed.
