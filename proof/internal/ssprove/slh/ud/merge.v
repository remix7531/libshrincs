(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.merge

    Causal selection between two independent uniform tables. Row [k] of the
    merged table is the row of the first table when [sel] holds on the merged
    prefix and the row of the second table otherwise. Since [sel] depends only
    on the already merged rows, the merged table is uniform, and the two
    sampled tables are coupled with one sampled table. *)

From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma r_dead_bytes_L {B C : choiceType} n (c0 : raw_code B) (c1 : raw_code C)
    (pre : precond) (post : postcond B C) :
  ⊢ ⦃ pre ⦄ c0 ≈ c1 ⦃ post ⦄ ->
  ⊢ ⦃ pre ⦄ (_ ← dBytes n ;; c0) ≈ c1 ⦃ post ⦄.
Proof.
move=> h.
elim: n => [|n ih].
- rewrite /dBytes /=.
  exact: h.
- rewrite /dBytes /= /dByte /=.
  setoid_rewrite bind_assoc.
  cbv beta iota.
  change (⊢ ⦃ pre ⦄ (a ← sample uniform 256 ;; (x ← sample_bytes n ;; c0)) ≈ c1 ⦃ post ⦄).
  eapply r_dead_sample_L; first exact: LosslessOp_uniform.
  exact: ih.
Qed.

Section Merge.
Context (n16 : nat) (sel : seq (bytes n16) -> bool).

(** Rows are sampled pairwise; each merged row keeps one sample of the pair. *)
Fixpoint merge_sample (n : nat) (acc : seq (bytes n16)) :
    raw_code (chList (bytes n16)) :=
  match n with
  | 0 => ret [::]
  | n'.+1 =>
      x ← dBytes n16 ;;
      z ← dBytes n16 ;;
      es ← merge_sample n' (rcons acc (if sel acc then x else z)) ;;
      ret ((if sel acc then x else z) :: es)
  end.

Lemma r_merge_sample n acc :
  ⊢ ⦃ λ '(h0, h1), h0 = h1 ⦄ merge_sample n acc ≈
    sample_seq (dBytes n16) n ⦃ eq ⦄.
Proof.
elim: n acc => [|n ih] acc.
- exact: rreflexivity_rule.
- cbn [merge_sample sample_seq].
  case hb: (sel acc).
  + eapply r_scheme_bind; first exact: sample_bytes_valid.
    move=> x.
    apply: r_dead_bytes_L.
    eapply r_bind; first exact: ih.
    move=> a0 a1.
    apply: r_ret => h0 h1 e.
    injection e => -> ->.
    reflexivity.
  + apply: r_dead_bytes_L.
    eapply r_scheme_bind; first exact: sample_bytes_valid.
    move=> z.
    eapply r_bind; first exact: ih.
    move=> a0 a1.
    apply: r_ret => h0 h1 e.
    injection e => -> ->.
    reflexivity.
Qed.

End Merge.
