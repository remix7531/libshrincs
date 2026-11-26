(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.sim_final

    The terminal step of the simulation: the leaves a forgery opens, the
    first of them that no signature revealed, and the secret the forgery
    reveals there. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.open_pre.
From Shrincs.internal.ssprove.lib Require Import games.open_pre_average
  games.open_pre_events games.open_pre_defer.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss bridge.model games bridge.table
  fors.coverage fors.cover fors.sim_keys fors.sim_data fors.sim_sign
  fors.sim_sample fors.sim fors.sim_inv fors.sim_gen fors.sim_open
  sampling.th_form fors.leaf_hop fors.classes fors.sim_sign_rel fors.parse
  fors.itsr fors.sim_link model.fors model.hypertree model.signature
  hypertree.forgery bridge.digest bridge.digits bridge.verify instance
  fors.cover_hop.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_wots_sched slh_fors_sched slh_fors_ts slh_secret_schedule
  slh_fors_instance_count expn.

(** The ten leaves a forged signature reveals: flat slot and secret. *)
Definition slh_forged_pairs (pk : slh_public_key) (cm : slh_message)
    (sig : slh_signature) : seq (nat * bytes 16) :=
  match slh_fors_parse pk cm sig with
  | Some (a, idx, fs) =>
      [seq (slh_fors_leaf_flat a (shrincs_slh_fors_index idx j),
            (tnth fs j).1) | j <- enum 'I_slh_fors_count]
  | None => [::]
  end.

(** The first revealed leaf that is not opened yet. *)
Definition slh_pick (pk : slh_public_key) (cm : slh_message)
    (sig : slh_signature) (opened : seq nat) : nat * bytes 16 :=
  head (0, zeros 16)
    [seq sm <- slh_forged_pairs pk cm sig | sm.1 \notin opened].

Lemma slh_parse_coord pk cm sig a idx fs :
  slh_fors_parse pk cm sig = Some (a, idx, fs) ->
  a = slh_sign_coord (slice sig 0 16) pk cm /\
  idx = slh_sign_indices (slice sig 0 16) pk cm.
Proof.
have hf : int_to_bytes (uint U8 0) 1 ++ int_to_bytes (uint U8 (size cm.1)) 1 ++
    cm.1 ++ cm.2 = slh_frame cm := erefl.
rewrite /slh_fors_parse hf.
rewrite /slh_sign_coord /slh_sign_indices.
case: (slh_dsa_digest_message (slice sig 0 16) pk.1 pk.2 (slh_frame cm))
  => [[md tree] leaf].
case hs: (size cm.1 <= 255) => //=.
case hc: ((size sig == SPHX_SIGNATURE_SIZE) && _) => //.
move=> [<- <- _].
by split.
Qed.

Lemma slh_forged_pairs_slots pk cm sig a idx fs :
  slh_fors_parse pk cm sig = Some (a, idx, fs) ->
  [seq sm.1 | sm <- slh_forged_pairs pk cm sig] =
  slh_sign_slots (slice sig 0 16) pk cm.
Proof.
move=> hp.
have [ha hi] := slh_parse_coord _ _ _ _ _ _ hp.
rewrite /slh_forged_pairs hp.
subst a idx.
rewrite -map_comp.
by [].
Qed.

Lemma slh_pick_spec pk cm sig opened :
  (exists2 sm, sm \in slh_forged_pairs pk cm sig & sm.1 \notin opened) ->
  slh_pick pk cm sig opened \in slh_forged_pairs pk cm sig /\
  (slh_pick pk cm sig opened).1 \notin opened.
Proof.
move=> [sm hin hno].
rewrite /slh_pick.
case hq: [seq sm0 <- slh_forged_pairs pk cm sig | sm0.1 \notin opened]
  => [|x r].
- exfalso.
  have : sm \in [seq sm0 <- slh_forged_pairs pk cm sig | sm0.1 \notin opened]
    by rewrite mem_filter hno hin.
  by rewrite hq.
- have : x \in [seq sm0 <- slh_forged_pairs pk cm sig | sm0.1 \notin opened]
    by rewrite hq in_cons eqxx.
  by rewrite mem_filter => /andP [hx hxin].
Qed.

(* ------------------------------------------------------------------ *)
(** ** An uncovered forgery reveals a leaf that no signature opened *)

Lemma slh_digit_slot_gen (B j d : nat) :
  j < 10 -> d < B -> j * B + d < 10 * B.
Proof.
move=> hj hd.
apply: leq_trans (_ : j.+1 * B <= _).
- by rewrite mulSn addnC ltn_add2r.
- by rewrite leq_mul2r hj orbT.
Qed.

Lemma slh_itsr_opened_lt R m c :
  c \in slh_itsr_opened R m -> c.2 < slh_fors_span.
Proof.
rewrite /slh_itsr_opened.
case: (slh_dsa_digest_message R m.1 m.2.1 m.2.2) => [[md tree] leaf].
cbv zeta iota beta.
move/mapP => [j hj ->] /=.
rewrite mem_iota in hj.
move: hj => /andP [_ hj].
rewrite add0n in hj.
have hd := shrincs_slh_spec_base_digit_bound md 13 10 j.
exact: slh_digit_slot_gen hj hd.
Qed.

Lemma slh_slot_inj (I I' j j' : nat) :
  j < slh_fors_span -> j' < slh_fors_span ->
  (I * slh_fors_span + j)%nat = (I' * slh_fors_span + j')%nat ->
  I = I' /\ j = j'.
Proof.
move=> hj hj' he.
have hs : 0 < slh_fors_span by exact: slh_fors_span_gt0.
have e1 : (I * slh_fors_span + j) %/ slh_fors_span = I.
{ by rewrite divnMDl // (divn_small hj) addn0. }
have e2 : (I' * slh_fors_span + j') %/ slh_fors_span = I'.
{ by rewrite divnMDl // (divn_small hj') addn0. }
have e3 : (I * slh_fors_span + j) %% slh_fors_span = j.
{ by rewrite modnMDl (modn_small hj). }
have e4 : (I' * slh_fors_span + j') %% slh_fors_span = j'.
{ by rewrite modnMDl (modn_small hj'). }
split.
- by rewrite -e1 -e2 he.
- by rewrite -e3 -e4 he.
Qed.

Lemma slh_uncovered_slot pk log ilog table cm sig a idx fs :
  rand_inv pk log ilog table -> slh_message_valid cm -> cm \notin log ->
  slh_fors_parse pk cm sig = Some (a, idx, fs) ->
  ~~ itsr.itsr_win shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_g ilog
       (slice sig 0 16, slh_itsr_message pk cm) ->
  exists2 sm, sm \in slh_forged_pairs pk cm sig &
    sm.1 \notin slh_ilog_slots ilog.
Proof.
move=> hri hv hnl hp hnw.
have hs : size cm.1 <= 255 by move: hv => /andP [h _].
have hctx : all (fun km => (km.2.1 == (slice sig 0 16, slh_itsr_message pk cm).2.1)
    && (km.2.2.1 == (slice sig 0 16, slh_itsr_message pk cm).2.2.1)) ilog.
{ apply/allP => km hkm.
  have [cm' hcm' [he hv']] := hri.2 km hkm.
  by rewrite he /slh_itsr_message /= !eqxx. }
have hfresh : (slice sig 0 16, slh_itsr_message pk cm) \notin ilog.
{ apply/negP => hin.
  have [cm' hcm' [he hv']] := hri.2 _ hin.
  have hs' : size cm'.1 <= 255 by move: hv' => /andP [h _].
  have hc := slh_itsr_message_inj pk cm cm' hs hs' he.
  by move/negP: hnl; apply; rewrite hc. }
rewrite (slh_itsr_win_opened ilog _ hctx) hfresh andTb in hnw.
have [c hc hnot] := elimT allPn hnw.
have hlt := slh_itsr_opened_lt _ _ _ hc.
have hsl : (c.1 * slh_fors_span + c.2)%nat \in
    slh_sign_slots (slice sig 0 16) pk cm.
{ rewrite slh_sign_slots_itsr /slh_itsr_slots.
  by apply/mapP; exists c. }
rewrite -(slh_forged_pairs_slots _ _ _ _ _ _ hp) in hsl.
case/mapP: hsl => sm hsm hsm1.
exists sm => //.
rewrite -hsm1.
apply/negP => hin.
rewrite /slh_ilog_slots in hin.
case/flattenP: hin => ss /mapP [e he ->] hin.
rewrite /slh_itsr_slots in hin.
case/mapP: hin => c' hc' hc'e.
have hlt' := slh_itsr_opened_lt _ _ _ hc'.
have [e1 e2] := slh_slot_inj _ _ _ _ hlt hlt' hc'e.
have : c = c' := injective_projections c c' e1 e2.
move=> hcc.
move/negP: hnot; apply.
apply/flatten_mapP.
exists e => //.
by rewrite hcc.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The event of the cover game, read off the heap of the simulation *)

(** The leaves of a forged signature carry the images of the honest
    secrets: the one data fact that an accepted forgery must provide. *)
Definition slh_honest_leaves
    (st : shrincs_slh_secret_table * slh_public_key)
    (cand : slh_message * slh_signature) : Prop :=
  exists a idx fs,
    slh_fors_parse st.2 cand.1 cand.2 = Some (a, idx, fs) /\
    forall j : 'I_slh_fors_count,
      shrincs_slh_sha256_hash st.2.1
        (shrincs_slh_fors_address a 0 (shrincs_slh_fors_index idx j))
        [:: (tnth fs j).1] =
      shrincs_slh_fors_leaf shrincs_slh_table st.2.1 st.1 a
        (shrincs_slh_fors_index idx j).

(** An accepted forgery is fresh, valid and has honest leaves, in every state
    whose public root is the root of its keys. *)
Definition slh_acc_honest (acc : slh_acc_fn) : Prop :=
  forall st log cand, st.2.2 = slh_model_root st.2.1 st.1 ->
    acc st log cand ->
    slh_honest_leaves st cand /\ cand.1 \notin log /\
    slh_message_valid cand.1.

(** A committed slot reads its tweak and its stored secret. *)
Lemma target_at_slot (xs : seq (bytes 16)) j :
  size xs = size slh_fors_ts -> j < size xs ->
  open_pre.target_at sim_T slh_fors_ts xs j =
  Some (slh_fors_slot_tweak j, nth (zeros 16) xs j).
Proof.
move=> hs hj.
have hz : size (zip slh_fors_ts xs) = size xs by rewrite size_zip hs minnn.
have hjt : j < size slh_fors_ts by rewrite -hs.
rewrite /open_pre.target_at.
rewrite (nth_map (slh_fors_slot_tweak 0, zeros 16)) ?hz //.
rewrite nth_zip // /=.
by rewrite (nth_slh_fors_ts j hjt).
Qed.

(** The hash of a leaf slot is the hash of its address. *)
Lemma slh_th_slot pp j y :
  th_eval sim_T pp (slh_fors_slot_tweak j) (shrincs_fors_dspr_encode y) =
  shrincs_slh_sha256_hash pp
    (shrincs_slh_fors_address (slh_fors_inst (j %/ slh_fors_span)) 0
      (j %% slh_fors_span)) [:: y].
Proof.
symmetry.
exact: (shrincs_slh_sha256_hash_Th pp
  (shrincs_slh_fors_address (slh_fors_inst (j %/ slh_fors_span)) 0
    (j %% slh_fors_span)) [:: y] erefl).
Qed.

(** A parsed forgery names the slots of its instance. *)
Lemma slh_flat_slot a index :
  a.1.1 = 0 -> a.2 < 2 ^ slh_xmss_height -> index < slh_fors_span ->
  slh_fors_inst (slh_fors_leaf_flat a index %/ slh_fors_span) = a /\
  slh_fors_leaf_flat a index %% slh_fors_span = index.
Proof.
move=> hl hk hi.
have hs := slh_fors_span_gt0.
split.
- rewrite /slh_fors_leaf_flat divnMDl // (divn_small hi) addn0.
  exact: slh_fors_inst_flat.
- by rewrite /slh_fors_leaf_flat modnMDl (modn_small hi).
Qed.

Section Event.
Context (acc : slh_acc_fn).

(** What the terminal check of the cover game computes, from the heap of
    the simulation: the filtered forgery is accepted and not covered. *)
Definition fors_event (cand : slh_message * slh_signature) (h : heap) : bool :=
  match get_heap h sim_state_loc with
  | Some (kW, (ys, pk)) =>
      [&& ~~ get_heap h slh_done_loc, ~~ get_heap h itsr.itsr_done_loc,
          acc (slh_keys kW (get_heap h open_pre.targets_loc), pk)
            (get_heap h slh_log_loc) cand &
          ~~ itsr.itsr_win shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_g
               (get_heap h slh_itsr_log_loc) (slh_itsr_input pk cand)]
  | None => false
  end.

(** The same event on the heap of the cover game. *)
Definition cover_event (cand : slh_message * slh_signature) (h : heap) : bool :=
  match slh_check_pair acc h cand with
  | Some r => r.1 && ~~ r.2
  | None => false
  end.

(** The simulation's own facts about a generated state. *)
Definition fors_ready (h : heap) : Prop :=
  exists kW ys pk,
    get_heap h sim_state_loc = Some (kW, (ys, pk)) /\
    sim_some (slh_keys kW (get_heap h open_pre.targets_loc)) pk h
      (get_heap h slh_itsr_log_loc) (get_heap h slh_randomizers_loc).

Lemma cover_event_fors h0 h1 cand :
  sim_inv (h0, h1) ->
  cover_event cand h0 = fors_event cand h1 /\
  (cover_event cand h0 -> fors_ready h1).
Proof.
move=> hpre.
have hpre' := hpre.
rewrite /sim_inv in hpre'.
case: hpre' => [hig [hlog [hcnt [hdone [hrand [hilog [hic [hid hmatch]]]]]]]].
rewrite /cover_event /slh_check_pair /fors_event.
case hs: (get_heap h0 slh_state_loc) => [[keys pk]|].
- have [kW [ys hf]] := sim_state_some h0 h1 keys pk hpre hs.
  case: hf => [hS hk hkW hxs hys].
  rewrite hS.
  split.
  + rewrite -hdone -hid -hlog -hilog hk.
    case: (get_heap h0 slh_done_loc) => //=.
    case: (get_heap h0 itsr.itsr_done_loc) => //=.
  + move=> _.
    exists kW, ys, pk.
    split => //.
    move: hmatch; rewrite hs => hm.
    rewrite -hk -hilog -hrand.
    exact: hm.
- have := sim_state_none h0 h1 hpre hs.
  move=> hn.
  by rewrite hn.
Qed.

(** The candidate of the reduction: the first revealed leaf that was not
    opened, with the secret the forgery reveals there. *)
Definition fors_pick (cand : slh_message * slh_signature) (h : heap) :
    nat * dspr.node :=
  match get_heap h sim_state_loc with
  | Some (kW, (ys, pk)) =>
      slh_pick pk cand.1 cand.2 (slh_ilog_slots (get_heap h slh_itsr_log_loc))
  | None => (0, zeros 16)
  end.

Lemma fors_success cand h :
  slh_acc_honest acc ->
  fors_event cand h -> fors_ready h ->
  exo_event sim_T shrincs_fors_dspr_encode slh_fors_ts
    (fun s _ => psi_succ sim_T shrincs_fors_dspr_encode s)
    (fors_pick cand h, h).
Proof.
move=> hacc hev [kW [ys [pk [hS hsome]]]].
rewrite /fors_event hS in hev.
case/and4P: hev => hd hid hac hnw.
move: hsome; rewrite /sim_some hS.
move=> [pa [pb [pc [pd [pe [pf [pg [ph [pi [pj [pk' [pl pctx]]]]]]]]]]]].
have [hhon [hfresh hvalid]] := hacc (slh_keys kW (get_heap h open_pre.targets_loc), pk) _ _ pj hac.
have [a0 [idx [fs [hparse hleaves]]]] := hhon.
set (xs := get_heap h open_pre.targets_loc) in *.
have hnw' : ~~ itsr.itsr_win shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_g
    (get_heap h slh_itsr_log_loc) (slice cand.2 0 16, slh_itsr_message pk cand.1)
  := hnw.
have [sm hsm hnot] := slh_uncovered_slot pk (get_heap h slh_log_loc)
  (get_heap h slh_itsr_log_loc) (get_heap h slh_randomizers_loc) cand.1 cand.2
  a0 idx fs (conj pl pctx) hvalid hfresh hparse hnw'.
have [hpin hpno'] := slh_pick_spec pk cand.1 cand.2
  (slh_ilog_slots (get_heap h slh_itsr_log_loc)) (ex_intro2 _ _ sm hsm hnot).
set (P := slh_pick pk cand.1 cand.2
  (slh_ilog_slots (get_heap h slh_itsr_log_loc))) in *.
have hpno : P.1 \notin get_heap h open_pre.opened_loc.
{ apply/negP => hin.
  by move/negP: hpno'; apply; exact: pk' _ hin. }
have hpin' := hpin.
rewrite /slh_forged_pairs hparse in hpin'.
case/mapP: hpin' => j _ hj.
have [ha0 [ha1 ha2]] := slh_fors_parse_range _ _ _ _ _ _ hparse.
have hmem : P.1 \in [seq sm.1 | sm <- slh_forged_pairs pk cand.1 cand.2]
  := map_f _ hpin.
rewrite (slh_forged_pairs_slots _ _ _ _ _ _ hparse) in hmem.
have hlt := allP (slh_sign_slots_lt (slice cand.2 0 16) pk cand.1) _ hmem.
have hsz : size xs = size slh_fors_ts :=
  etrans pd (esym slh_fors_ts_size_sched).
have hx2 : size xs = (slh_fors_instance_count * slh_fors_span)%nat :=
  etrans pd size_slh_fors_sched.
have hlt' : P.1 < size xs by rewrite hx2.
have ht := target_at_slot xs P.1 hsz hlt'.
rewrite /exo_event /exo /fors_pick hS /=.
rewrite pf ht.
have hcond : [&& ~~ get_heap h open_pre.done_loc,
    get_heap h open_pre.initialized_loc, get_heap h open_pre.revealed_loc &
    P.1 \notin get_heap h open_pre.opened_loc].
{ by rewrite pi pg ph. }
rewrite hcond.
suff hmain : th_eval sim_T pk.1 (slh_fors_slot_tweak P.1)
    (shrincs_fors_dspr_encode P.2) ==
  th_eval sim_T pk.1 (slh_fors_slot_tweak P.1)
    (shrincs_fors_dspr_encode (nth (zeros 16) xs P.1)) by exact: hmain.
set (index := shrincs_slh_fors_index idx j) in hj.
have hP1 : P.1 = slh_fors_leaf_flat a0 index := congr1 fst hj.
have hP2 : P.2 = (tnth fs j).1 := congr1 snd hj.
have hi : index < slh_fors_span := slh_fors_index_lt idx j.
have [hi1 hi2] := slh_flat_slot a0 index ha0 ha2 hi.
rewrite !slh_th_slot.
rewrite hP2.
rewrite hP1 in hi1 hi2 *.
rewrite hi1 hi2.
apply/eqP.
rewrite (hleaves j).
rewrite -/index.
have hI : (a0.1.2 * 2 ^ slh_xmss_height + a0.2)%nat < slh_fors_instance_count.
{ rewrite slh_fors_instance_count_eq /=.
  exact: slh_idx_lt_gen ha1 ha2. }
have hsec := slh_keys_fors_secret kW xs
  (a0.1.2 * 2 ^ slh_xmss_height + a0.2)%nat index pc pd hI hi.
rewrite (slh_fors_inst_flat a0 ha0 ha2) in hsec.
change (shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_address a0 0 index)
  [:: slh_fors_secret (slh_keys kW xs) a0 index] =
  shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_address a0 0 index)
  [:: nth (zeros 16) xs (slh_fors_leaf_flat a0 index)]).
by rewrite hsec.
Qed.

End Event.
