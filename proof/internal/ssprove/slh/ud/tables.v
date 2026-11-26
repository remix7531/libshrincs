(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.tables

    Sampling a key table over an appended schedule samples the first part and
    then the second, and stacks the first part over the second. *)

From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules.
From Shrincs.internal.ssprove.slh Require Import params bridge.table games
  sampling.rhl_eq ud.pairs.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".
Local Opaque dBytes.

(** The table that gives address [a] the sampled key. *)
Fixpoint keys_stack (addresses : seq shrincs_slh_secret_address)
    (ks : seq (bytes 16)) (base : shrincs_slh_secret_table) :
    shrincs_slh_secret_table :=
  match addresses, ks with
  | a :: rest, k :: ks' => setm (keys_stack rest ks' base) a k
  | _, _ => base
  end.

Lemma sample_seq_S' (d : dist (bytes 16)) n :
  sample_seq d n.+1 = (x ← d ;; xs ← sample_seq d n ;; ret (x :: xs)).
Proof. reflexivity. Qed.

Lemma slh_sample_keys_cons a A :
  slh_sample_keys (a :: A) =
  (key ← dBytes 16 ;; keys ← slh_sample_keys A ;; ret (setm keys a key)).
Proof. reflexivity. Qed.

Lemma slh_sample_keys_cat A B :
  slh_sample_keys (A ++ B) =
  (ks ← sample_seq (dBytes 16) (size A) ;;
   tB ← slh_sample_keys B ;;
   ret (keys_stack A ks tB)).
Proof.
elim: A => [|a A ih].
- rewrite /= bind_ret.
  reflexivity.
- have -> : size (a :: A) = (size A).+1 := erefl.
  rewrite cat_cons slh_sample_keys_cons ih sample_seq_S'.
  generalize (dBytes 16) as d.
  move=> d.
  repeat setoid_rewrite bind_assoc.
  reflexivity.
Qed.

Lemma keys_stack_setm (A : seq shrincs_slh_secret_address) ks
    (a : shrincs_slh_secret_address) k (t : shrincs_slh_secret_table) :
  a \notin A ->
  keys_stack A ks (setm t a k) = setm (keys_stack A ks t) a k.
Proof.
elim: A ks => [|b A ih] [|k' ks] //=.
move=> hn.
move: hn.
rewrite inE negb_or => /andP [hab hA].
rewrite ih // setmC.
all: first [exact: hab | reflexivity].
Qed.

Lemma keys_stack_comm (A B : seq shrincs_slh_secret_address) ks ys
    (base : shrincs_slh_secret_table) :
  (forall a, a \in A -> a \notin B) ->
  keys_stack B ys (keys_stack A ks base) = keys_stack A ks (keys_stack B ys base).
Proof.
elim: A ks => [|a A ih] [|k ks] hd //=.
rewrite (keys_stack_setm B ys a k _ (hd a (mem_head _ _))).
rewrite ih //.
move=> a' ha'; apply: hd.
by rewrite inE ha' orbT.
Qed.

(** Splitting a sampled list along a predicate splits the stacked table. *)
Section PartTable.
Context (P : pred shrincs_slh_secret_address).

Lemma keys_stack_nil (A : seq shrincs_slh_secret_address)
    (base : shrincs_slh_secret_table) : keys_stack A [::] base = base.
Proof. by case: A. Qed.

Lemma keys_stack_part L ks (base : shrincs_slh_secret_table) :
  uniq L ->
  keys_stack L ks base =
  keys_stack [seq a <- L | ~~ P a] (part P L ks).1
    (keys_stack [seq a <- L | P a] (part P L ks).2 base).
Proof.
elim: L ks => [|a L ih] [|k ks] hu //=.
- by rewrite !keys_stack_nil.
- case/andP: hu => hn hu.
  rewrite (ih ks hu).
  case hP: (P a) => /=.
  + have hna : a \notin [seq b <- L | ~~ P b].
    { by rewrite mem_filter negb_and orbC /= hn. }
    rewrite (keys_stack_setm [seq b <- L | ~~ P b] (part P L ks).1 a k _ hna).
    reflexivity.
  + reflexivity.
Qed.

End PartTable.

(** Lookups in a stacked table. *)
Lemma getm_stack_out (A : seq shrincs_slh_secret_address) ks
    (base : shrincs_slh_secret_table) x :
  x \notin A -> getm (keys_stack A ks base) x = getm base x.
Proof.
elim: A ks => [|a A ih] ks hx.
- reflexivity.
- case: ks => [|k ks].
  + by rewrite keys_stack_nil.
  + have hxa : x != a.
    { apply/negP => /eqP e.
      move: hx; rewrite e in_cons eqxx.
      by []. }
    have hx' : x \notin A.
    { move: hx; rewrite in_cons negb_or => /andP [_ h].
      exact: h. }
    change (getm (setm (keys_stack A ks base) a k) x = getm base x).
    rewrite setmE.
    have -> : (x == a) = false by apply/negbTE.
    exact: ih _ hx'.
Qed.

Lemma getm_stack_in (A : seq shrincs_slh_secret_address) ks
    (b1 b2 : shrincs_slh_secret_table) x :
  size ks = size A -> x \in A ->
  getm (keys_stack A ks b1) x = getm (keys_stack A ks b2) x.
Proof.
elim: A ks => [|a A ih] ks hs hx.
- by move: hx; rewrite in_nil.
- case: ks hs => [|k ks] hs.
  + by [].
  + have hs' : size ks = size A by move: hs => [].
    change (getm (setm (keys_stack A ks b1) a k) x =
      getm (setm (keys_stack A ks b2) a k) x).
    rewrite !setmE.
    case hxa: (x == a) => //.
    apply: ih => //.
    by move: hx; rewrite inE hxa.
Qed.

Lemma getm_stack_nth (A : seq shrincs_slh_secret_address) ks
    (base : shrincs_slh_secret_table) (a0 : shrincs_slh_secret_address)
    (k0 : bytes 16) j :
  uniq A -> size ks = size A -> j < size A ->
  getm (keys_stack A ks base) (nth a0 A j) = Some (nth k0 ks j).
Proof.
elim: A ks j => [|a A ih] ks j hu hs hj.
- by [].
- case: ks hs => [|k ks] hs.
  + by [].
  + have hs' : size ks = size A by move: hs => [].
    case: j hj => [|j] hj.
    * change (getm (setm (keys_stack A ks base) a k) a = Some k).
      by rewrite setmE eqxx.
    * case/andP: hu => hn hu.
      change (getm (setm (keys_stack A ks base) a k) (nth a0 A j) =
        Some (nth k0 ks j)).
      rewrite setmE.
      have -> : (nth a0 A j == a) = false.
      { apply/negbTE/negP => /eqP e.
        move: hn; rewrite -e.
        have : nth a0 A j \in A by apply: mem_nth; exact: hj.
        by move=> h; rewrite h. }
      exact: ih.
Qed.

(** Stacks of appended lists and the base of a stack. *)
Lemma keys_stack_cat (A B : seq shrincs_slh_secret_address)
    (ks1 ks2 : seq (bytes 16))
    (base : shrincs_slh_secret_table) :
  size ks1 = size A ->
  keys_stack (A ++ B) (ks1 ++ ks2) base =
  keys_stack A ks1 (keys_stack B ks2 base).
Proof.
elim: A ks1 => [|a A ih] ks1 hs.
- case: ks1 hs => [|k ks1] hs.
  + reflexivity.
  + by [].
- case: ks1 hs => [|k ks1] hs.
  + by [].
  + have hs' : size ks1 = size A by move: hs => [].
    change (setm (keys_stack (A ++ B) (ks1 ++ ks2) base) a k =
      setm (keys_stack A ks1 (keys_stack B ks2 base)) a k).
    by rewrite (ih ks1 hs').
Qed.

Lemma getm_stack_base (A : seq shrincs_slh_secret_address) (ks : seq (bytes 16))
    (b1 b2 : shrincs_slh_secret_table) x :
  size ks = size A -> getm b1 x = getm b2 x ->
  getm (keys_stack A ks b1) x = getm (keys_stack A ks b2) x.
Proof.
move=> hs hb.
case hx: (x \in A).
- exact: getm_stack_in hs hx.
- have hn : x \notin A by rewrite hx.
  by rewrite !getm_stack_out.
Qed.

Lemma getm_take_stack (Pb : seq shrincs_slh_secret_address) (E kn : seq (bytes 16))
    (rest : seq shrincs_slh_secret_address) k x :
  size E = size Pb -> size kn = size rest ->
  (forall a, a \in take k Pb -> a \notin rest) ->
  x \notin drop k Pb ->
  getm (keys_stack (take k Pb) (take k E)
    (keys_stack rest kn (@emptym _ _))) x =
  getm (keys_stack rest kn (keys_stack Pb E (@emptym _ _))) x.
Proof.
move=> hE hkn hd hx.
have hst : size (take k E) = size (take k Pb).
{ by rewrite !size_take hE. }
have hd' : forall a, a \in rest -> a \notin take k Pb.
{ move=> a ha.
  apply/negP => hin.
  by move: (hd a hin); rewrite ha. }
rewrite (keys_stack_comm rest (take k Pb) kn (take k E) emptym hd').
have ecat : keys_stack Pb E (@emptym _ _) =
  keys_stack (take k Pb) (take k E)
    (keys_stack (drop k Pb) (drop k E) (@emptym _ _)).
{ rewrite -(keys_stack_cat (take k Pb) (drop k Pb) (take k E) (drop k E)
    emptym hst).
  by rewrite !cat_take_drop. }
rewrite ecat.
apply: getm_stack_base => //.
apply: getm_stack_base => //.
rewrite getm_stack_out //.
Qed.
