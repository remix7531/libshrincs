(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.fors.itsr

    The ITSR filter of the stateless forgery classifier. A transcript records
    the randomizer and message of every fresh randomizer sampling, which are
    exactly the queries the cached ITSR reduction makes, and the forged
    candidate. A forgery whose digest is covered by the logged digests wins
    the ITSR game with the logged pairs. The remaining forgeries open some
    selected leaf that no signature opened.

    The transcript sampler is an interface to the stateless simulator, as in
    [fors.leaf]. It is not a proof that the concrete signing experiment has
    this distribution. The stateless bound does not use this filter: its
    ITSR event is the hop of [fors.cover_hop]. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import games fors.coverage.
From mathcomp Require Import reals distr.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Module fors_itsr.

(** The accepted bit includes freshness and validity of the submitted
    message and the verification of its signature. The log lists the
    randomizer and message of each fresh sampling, in order. Router freshness
    is the field [fresh]: an accepted candidate was never signed and is
    valid. *)
Record interface := {
  view : choice_type;
  transcript : dist view;
  public_key : view -> slh_public_key;
  signed : view -> seq (bytes 16 * slh_message);
  candidate : view -> slh_message * slh_signature;
  accepted : view -> bool;
  signed_valid : forall v,
    all (fun p => (size p.2.1 <= 255)%nat) (signed v);
  fresh : forall v,
    accepted v ->
    (size (candidate v).1.1 <= 255)%nat /\
    (candidate v).1 \notin [seq p.2 | p <- signed v]
}.

Section Games.
Context (P : interface).

Definition log (v : view P) :
    seq (kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf) :=
  [seq (p.1, slh_itsr_message (public_key P v) p.2) | p <- signed P v].

(** The ITSR pair of the forgery: its first sixteen bytes are the
    randomizer. *)
Definition itsr_candidate (v : view P) :
    kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf :=
  (slice (candidate P v).2 0 16,
   slh_itsr_message (public_key P v) (candidate P v).1).

(** The forgery wins ITSR with the logged pairs. *)
Definition win (v : view P) : bool :=
  itsr.itsr_win shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_g
    (log v) (itsr_candidate v).

Definition before (v : view P) := accepted P v.
Definition after (v : view P) := accepted P v && ~~ win v.

Definition G_fors_itsr (b : bool) : game A_export :=
  [package emptym;
    [ RUN.1 ] : { 'unit ~> 'bool } (_) {
      v ← transcript P ;;
      ret (if b then before v else after v)
    }
  ].

(** The ITSR pair of an accepted forgery is fresh. *)
Lemma accepted_fresh v : accepted P v -> itsr_candidate v \notin log v.
Proof.
move=> hacc.
have [hsize hnot] := fresh P v hacc.
rewrite /log /itsr_candidate.
apply: slh_itsr_fresh => //.
exact: signed_valid P v.
Qed.

(** The filter removes exactly the covered forgeries. *)
Lemma covered_win v :
  accepted P v -> ~~ after v -> win v.
Proof.
rewrite /after => hacc.
by rewrite hacc /= negbK.
Qed.

Lemma itsr_gap_bound v :
  (before v)%:R - (after v)%:R <= (win v)%:R :> R.
Proof.
rewrite /before /after.
case: (accepted P v); last by rewrite /= subrr; case: (win v).
by case: (win v); rewrite /= ?subrr ?subr0 ?lerr.
Qed.

Lemma log_context v :
  all (fun km => (km.2.1 == (itsr_candidate v).2.1) &&
    (km.2.2.1 == (itsr_candidate v).2.2.1)) (log v).
Proof.
apply/allP => km /mapP [p hp ->] /=.
by rewrite !eqxx.
Qed.

(** An accepted forgery that does not win ITSR selects a leaf, by its hypertree
    coordinate and flat FORS index, that no logged signature opened. *)
Lemma uncovered_unopened v :
  accepted P v -> ~~ win v ->
  exists2 c, c \in slh_itsr_opened (itsr_candidate v).1 (itsr_candidate v).2 &
    c \notin flatten [seq slh_itsr_opened km.1 km.2 | km <- log v].
Proof.
move=> hacc hlose.
have hwin := slh_itsr_win_opened (log v) (itsr_candidate v) (log_context v).
have hfresh := accepted_fresh v hacc.
move: hlose.
rewrite /win hwin hfresh andTb => hl.
case/allPn: hl => c hc hnot.
by exists c.
Qed.

End Games.
End fors_itsr.
