(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.canonical

    Terminal forwarding adversaries preserve zero-success endpoints under
    arbitrary prefix computation and nominal separation. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.stateful_rom.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Definition terminal_measure (T : choice_type) (op : nat) (c : raw_code T) :
    raw_code 'bool :=
  candidate ← c ;; opr (mkopsig op T 'bool) candidate (fun b => ret b).

Definition terminal_adversary (T : choice_type) (op : nat) (A : nom_package) :=
  exists c : raw_code T, resolve A RUN tt = terminal_measure T op c.

Lemma terminal_measure_rename T op pi c :
  pi ∙ terminal_measure T op c = terminal_measure T op (pi ∙ c).
Proof. by rewrite /terminal_measure mcode_bind. Qed.

Lemma terminal_adversary_zero T op (A G : nom_package) :
  terminal_adversary T op A ->
  (forall candidate h,
    dfst (Pr_code (resolve G (mkopsig op T 'bool) candidate) h) true = 0) ->
  Pr' (A ∘ G)%sep true = 0.
Proof.
move=> [c hc] hz.
pose pi := fresh G A.
have hd : disj (pi ∙ A) G by rewrite disjC; exact: fresh_disjoint.
rewrite -{1}(@rename_alpha _ A pi).
rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link.
rewrite -rename_resolve hc terminal_measure_rename.
rewrite /terminal_measure code_link_bind.
apply: sf_bind_zero => candidate h'.
cbn [code_link].
rewrite bind_ret.
exact: hz.
Qed.

Lemma terminal_adversary_link (T U : choice_type) op op' (A B : nom_package)
    (d : T -> raw_code U) :
  terminal_adversary T op A ->
  (forall candidate, resolve B (mkopsig op T 'bool) candidate =
    terminal_measure U op' (d candidate)) ->
  terminal_adversary U op' (A ∘ B)%sep.
Proof.
move=> [c hc] hd.
exists (candidate ← code_link c (A #: B) ;;
  fresh A B ∙ d candidate).
rewrite sep_linkE /share_link /= resolve_link hc.
rewrite /terminal_measure code_link_bind bind_assoc.
apply: bind_cong; first reflexivity.
apply: functional_extensionality => candidate.
cbn [code_link].
rewrite bind_ret -rename_resolve hd terminal_measure_rename.
reflexivity.
Qed.
