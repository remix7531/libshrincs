(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.sampling.kprog

    Known-answer programs against the static target-collision game. A program
    [c] with pure value [v] and pure call trace [tr] queries the game only
    through [route_call]: in-class calls commit a target, other calls use EVAL.
    Under a known, unrevealed public seed the linked program returns [v pp] and
    commits exactly the in-class calls of [tr pp]. The combinators build the
    traces of the stateless universe from chains, compressions and trees. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh.sampling Require Import tcr_service.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From mathcomp Require Import word_ssrZ word.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

#[local] Arguments smtcr.SMTCR_game : simpl never.
Local Opaque smtcr.SMTCR_game.

Definition tcr_call : Type := (tweak * tcr_msg)%type.

(** One hash call: in the class it is a challenge target, otherwise EVAL. *)
Definition route_call (cls : tweak -> bool) (t : tweak) (m : tcr_msg) :
    raw_code (bytes 16) :=
  if cls t then opr tcr_query_op (t, m) (fun y => ret y)
  else opr tcr_eval_op (t, m) (fun y => ret y).

Section KProg.
Context (cls : tweak -> bool) (p : nat).

Definition class_calls (cs : seq tcr_call) : seq tcr_call :=
  [seq c <- cs | cls c.1].

Definition tcr_ready (pp : bytes 16) (h : heap) (cs : seq tcr_call) : Prop :=
  [/\ get_heap h tcr_pp_loc = Some pp, get_heap h tcr_rev_loc = false,
      uniq (get_heap h tcr_tws_loc ++ unzip1 (class_calls cs)) &
      size (get_heap h tcr_tws_loc) + size (class_calls cs) <= p].

Definition kprog {A : choiceType} (c : raw_code A) (v : bytes 16 -> A)
    (tr : bytes 16 -> seq tcr_call) : Prop :=
  forall (bit : bool) pp h (T : choiceType) (K : A -> raw_code T),
    tcr_ready pp h (tr pp) ->
    Pr_code (bind (code_link c (smtcr.SMTCR_game shrincs_thf cls p bit)) K) h =
    Pr_code (K (v pp)) (tcr_commit_heap h (class_calls (tr pp))).

Lemma kprog_ret {A : choiceType} (x : A) :
  kprog (ret x) (fun _ => x) (fun _ => [::]).
Proof.
move=> bit pp h T K _.
rewrite /class_calls /= /tcr_commit_heap /=.
cbn [code_link bind].
reflexivity.
Qed.

Lemma kprog_route t m :
  kprog (route_call cls t m) (fun pp => Th pp t m) (fun _ => [:: (t, m)]).
Proof.
move=> bit pp h T K [hp hr hu hb].
rewrite /route_call /class_calls /=.
case hc: (cls t).
- rewrite /class_calls /= hc /= in hu hb |- *.
  cbn [code_link].
  rewrite bind_assoc.
  rewrite (@tcr_query_known cls p bit T pp t m (fun y => bind (ret y) K) h hc hp hr).
  + by rewrite addn1 in hb.
  + by move: hu; rewrite cats1 rcons_uniq => /andP [].
  + reflexivity.
- cbn [code_link].
  rewrite bind_assoc.
  have hcn : ~~ cls t by rewrite hc.
  rewrite (@tcr_eval_known cls p bit T pp t m (fun y => bind (ret y) K) h hcn hp).
  reflexivity.
Qed.

Lemma kprog_bind {A B : choiceType} (c : raw_code A) (k : A -> raw_code B)
    (v : bytes 16 -> A) (tr : bytes 16 -> seq tcr_call)
    (v2 : A -> bytes 16 -> B) (tr2 : A -> bytes 16 -> seq tcr_call) :
  kprog c v tr ->
  (forall a, kprog (k a) (v2 a) (tr2 a)) ->
  kprog (bind c k) (fun pp => v2 (v pp) pp)
    (fun pp => tr pp ++ tr2 (v pp) pp).
Proof.
move=> h1 h2 bit pp h T K [hp hr hu hb].
rewrite code_link_bind bind_assoc.
have hc : class_calls (tr pp ++ tr2 (v pp) pp) =
    class_calls (tr pp) ++ class_calls (tr2 (v pp) pp).
{ by rewrite /class_calls filter_cat. }
rewrite hc in hu hb |- *.
have hready : tcr_ready pp h (tr pp).
{ split=> //.
  - exact: tcr_commit_prefix_fresh hu.
  - exact: tcr_commit_prefix_budget hb. }
rewrite (h1 bit pp h T
  (fun a => bind (code_link (k a) (smtcr.SMTCR_game shrincs_thf cls p bit)) K) hready).
rewrite (h2 (v pp) bit pp _ T K).
- split.
  + by rewrite tcr_commit_heap_seed.
  + by rewrite tcr_commit_heap_revealed.
  + exact: tcr_commit_suffix_fresh hu.
  + exact: tcr_commit_suffix_budget hb.
- by rewrite tcr_commit_heap_cat.
Qed.

Lemma kprog_conv {A : choiceType} (c : raw_code A) (v v' : bytes 16 -> A)
    (tr tr' : bytes 16 -> seq tcr_call) :
  (forall pp, v pp = v' pp) -> (forall pp, tr pp = tr' pp) ->
  kprog c v tr -> kprog c v' tr'.
Proof.
move=> hv ht hk bit pp h T K hr.
rewrite -hv -ht.
apply: hk.
by rewrite ht.
Qed.

Fixpoint mapM {A : Type} {B : choice_type} (f : A -> raw_code B) (xs : seq A) :
    raw_code (chList B) :=
  match xs with
  | [::] => ret [::]
  | x :: xs' =>
      y ← f x ;;
      ys ← mapM f xs' ;;
      ret (y :: ys)
  end.

Lemma kprog_mapM {A : Type} {B : choice_type} (f : A -> raw_code B)
    (v : A -> bytes 16 -> B) (tr : A -> bytes 16 -> seq tcr_call) (xs : seq A) :
  (forall x, kprog (f x) (v x) (tr x)) ->
  kprog (mapM f xs) (fun pp => [seq v x pp | x <- xs])
    (fun pp => flatten [seq tr x pp | x <- xs]).
Proof.
move=> hf.
elim: xs => [|x xs ih].
- exact: kprog_ret.
- have hk : forall y, kprog (bind (mapM f xs) (fun ys => ret (y :: ys)))
      (fun pp => y :: [seq v x0 pp | x0 <- xs])
      (fun pp => flatten [seq tr x0 pp | x0 <- xs]).
  { move=> y.
    have h2 := @kprog_bind _ _ (mapM f xs) (fun ys => ret (y :: ys))
      (fun pp => [seq v x0 pp | x0 <- xs])
      (fun pp => flatten [seq tr x0 pp | x0 <- xs])
      (fun ys _ => y :: ys) (fun _ _ => [::]) ih (fun ys => kprog_ret _).
    apply: kprog_conv h2.
    - by [].
    - by move=> pp; rewrite /= cats0. }
  have hc := @kprog_bind _ _ (f x) (fun y => bind (mapM f xs) (fun ys => ret (y :: ys)))
    (v x) (tr x) (fun y pp => y :: [seq v x0 pp | x0 <- xs])
    (fun _ pp => flatten [seq tr x0 pp | x0 <- xs]) (hf x) hk.
  apply: kprog_conv hc.
  + by [].
  + by [].
Qed.

End KProg.
