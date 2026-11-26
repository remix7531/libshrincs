(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.coverage

    The ITSR entries of a digest name the FORS leaves its signature opens.
    Coverage of a candidate by logged digests is exactly the statement that
    every selected leaf was opened before, and a fresh submitted message
    gives a fresh randomizer-message pair. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove.slh Require Import games bridge.digest.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt Lia.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(** The ITSR message of a signed context-message pair: the public key and the
    framed message. *)
Definition slh_itsr_message (pk : slh_public_key) (cm : slh_message) :
    kh_M shrincs_itsr_khf :=
  (pk.1, (pk.2, slh_frame cm)).

(** The leaves a signature opens, as a hypertree leaf coordinate and a flat
    FORS index. *)
Definition slh_itsr_opened (R : bytes 16) (m : kh_M shrincs_itsr_khf) :
    seq (nat * nat) :=
  let: (md, tree, leaf) := slh_dsa_digest_message R m.1 m.2.1 m.2.2 in
  let I := (Z.to_nat (wunsigned tree) * 512 + Z.to_nat (wunsigned leaf))%nat in
  [seq (I, j * 2 ^ 13 + nth 0%nat (base_2b md 13 10) j)%nat | j <- iota 0 10].

Lemma slh_frame_inj (cm cm' : slh_message) :
  size cm.1 <= 255 -> size cm'.1 <= 255 ->
  slh_frame cm = slh_frame cm' -> cm = cm'.
Proof.
case: cm => [c m]; case: cm' => [c' m'] /= hc hc'.
rewrite /slh_frame /= => he.
injection he as h2 hcat.
have hs : size c = size c'.
{ (* The context length byte determines the context length. *)
  move: hc hc' h2.
  rewrite !Z.div_1_r !zmod_pow2E => /leP hc /leP hc' h2.
  change (2 ^ Z.of_nat nat7.+1)%Z with 256%Z in h2.
  rewrite !Z.mod_mod in h2 => //.
  have e1 : (Z.of_nat (size c) mod 256 = Z.of_nat (size c))%Z.
  { apply: Z.mod_small.
    split; first lia.
    have hc2 : (size c <= 255)%coq_nat := hc.
    lia. }
  have e2 : (Z.of_nat (size c') mod 256 = Z.of_nat (size c'))%Z.
  { apply: Z.mod_small.
    split; first lia.
    have hc2 : (size c' <= 255)%coq_nat := hc'.
    lia. }
  rewrite e1 e2 in h2.
  lia. }
have /eqP := hcat.
rewrite eqseq_cat // => /andP[/eqP -> /eqP ->].
by [].
Qed.

Lemma slh_itsr_message_inj pk cm cm' :
  size cm.1 <= 255 -> size cm'.1 <= 255 ->
  slh_itsr_message pk cm = slh_itsr_message pk cm' -> cm = cm'.
Proof.
move=> h h' he.
apply: slh_frame_inj h h' _.
exact: (congr1 (fun m : kh_M shrincs_itsr_khf => m.2.2) he).
Qed.

(** Freshness of the submitted message gives freshness of the ITSR pair. The
    log lists the randomizer and context-message pair of each fresh sampling. *)
Lemma slh_itsr_fresh pk (L : seq (bytes 16 * slh_message)) R cm :
  size cm.1 <= 255 -> all (fun p => size p.2.1 <= 255) L ->
  cm \notin [seq p.2 | p <- L] ->
  (R, slh_itsr_message pk cm) \notin
    [seq (p.1, slh_itsr_message pk p.2) | p <- L].
Proof.
move=> hcm hall hnot.
apply/negP => /mapP [p hp he].
have hmsg := congr1 snd he.
have hp2 := allP hall p hp.
have hmsg' : slh_itsr_message pk cm = slh_itsr_message pk p.2 := hmsg.
have hpc := slh_itsr_message_inj pk cm p.2 hcm hp2 hmsg'.
move/negP: hnot; apply.
rewrite hpc.
apply/mapP; exists p => //.
Qed.

(** The entry of a leaf coordinate and a flat FORS index. *)
Definition slh_itsr_entry (m : kh_M shrincs_itsr_khf) (c : nat * nat) :
    shrincs_itsr_entry :=
  (m.1, m.2.1, c.1, c.2 %/ 2 ^ 13, c.2 %% 2 ^ 13)%nat.

Lemma slh_itsr_entry_inj m c c' :
  slh_itsr_entry m c = slh_itsr_entry m c' -> c = c'.
Proof.
case: c => [a b]; case: c' => [a' b'] /= he.
injection he as h1 h3 h4.
have hb := divn_eq b (2 ^ 13).
have hb' := divn_eq b' (2 ^ 13).
rewrite h3 h4 in hb.
rewrite -hb in hb'.
by rewrite h1 -hb'.
Qed.

Lemma slh_itsr_g_opened R m :
  shrincs_itsr_g R m = fset [seq slh_itsr_entry m c | c <- slh_itsr_opened R m].
Proof.
rewrite /shrincs_itsr_g /slh_itsr_opened.
case: (slh_dsa_digest_message R m.1 m.2.1 m.2.2) => [[md tree] leaf].
cbv zeta iota beta.
congr fset.
rewrite -map_comp.
apply/eq_in_map => j hj /=.
have hd := shrincs_slh_spec_base_digit_bound md 13 10 j.
rewrite /slh_itsr_entry /=.
rewrite divnMDl // (divn_small hd) addn0 modnMDl (modn_small hd).
by [].
Qed.

(** Coverage by the logged digests is exactly that every selected leaf was
    opened by a logged signature. *)
Lemma slh_itsr_covered_iff
    (log : seq (kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf))
    (cand : kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf) :
  all (fun km => (km.2.1 == cand.2.1) && (km.2.2.1 == cand.2.2.1)) log ->
  fsubset (shrincs_itsr_g cand.1 cand.2)
    (\bigcup_(km <- log) shrincs_itsr_g km.1 km.2)%fset =
  all (fun c => c \in flatten [seq slh_itsr_opened km.1 km.2 | km <- log])
    (slh_itsr_opened cand.1 cand.2).
Proof.
move=> hctx.
have hent : forall km, km \in log ->
    forall c, slh_itsr_entry km.2 c = slh_itsr_entry cand.2 c.
{ move=> km hkm c.
  have /andP[/eqP h1 /eqP h2] := allP hctx km hkm.
  by rewrite /slh_itsr_entry h1 h2. }
apply/idP/idP.
- (* A covered entry names a leaf opened by a logged digest. *)
  move/fsubsetP => hsub.
  apply/allP => c hc.
  have hin : slh_itsr_entry cand.2 c \in shrincs_itsr_g cand.1 cand.2.
  { by rewrite slh_itsr_g_opened in_fset; apply/mapP; exists c. }
  have /bigcupP [km hkm _ hkin] := hsub _ hin.
  rewrite slh_itsr_g_opened in_fset in hkin.
  have /mapP [c' hc' he] := hkin.
  rewrite (hent km hkm) in he.
  have hcc := slh_itsr_entry_inj cand.2 c c' he.
  subst c'.
  apply/flatten_mapP; exists km => //.
- (* An opened leaf has its entry in the union. *)
  move=> hall.
  apply/fsubsetP => e he.
  rewrite slh_itsr_g_opened in_fset in he.
  have /mapP [c hc ->] := he.
  have /flatten_mapP [km hkm hckm] := allP hall c hc.
  apply: (fsubsetP (bigcup_sup _ hkm _)) => //.
  rewrite slh_itsr_g_opened in_fset -(hent km hkm c).
  apply/mapP.
  exists c => //.
Qed.

(** The ITSR win of a candidate: fresh, and every selected leaf already opened. *)
Lemma slh_itsr_win_opened
    (log : seq (kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf))
    (cand : kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf) :
  all (fun km => (km.2.1 == cand.2.1) && (km.2.2.1 == cand.2.2.1)) log ->
  itsr.itsr_win shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_g log cand =
  (cand \notin log) &&
  all (fun c => c \in flatten [seq slh_itsr_opened km.1 km.2 | km <- log])
    (slh_itsr_opened cand.1 cand.2).
Proof.
move=> hctx.
rewrite /itsr.itsr_win.
by rewrite (slh_itsr_covered_iff log cand hctx).
Qed.
