(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.ud.merge_tables

    The key tables of the two worlds of a UD leg, built from the sampled
    lists, and the selection that decides which of the two samples of a pair
    the hybrid keeps. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  bridge.table games wots.classes wots.schedule ud.model ud.games ud.tables
  ud.disjoint ud.core ud.align ud.align0 ud.addr_facts ud.local ud.order
  ud.universe ud.agree_tables ud.static ud.real_inv.

#[local] Open Scope nat_scope.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".
Local Opaque ud_chains ud_hybrid_schedule slh_secret_schedule slh_ud_schedule slh_wots_keys.

Lemma ud_hybrid_schedule_filter s :
  [seq a <- ud_hybrid_schedule s | ud_pred s a] = ud_pblk s.
Proof.
case: s => [|s'].
- rewrite ud_hybrid_schedule_def.
  exact: ud_hybrid_schedule_filter_zero.
- rewrite ud_hybrid_schedule_def.
  exact: ud_hybrid_schedule_filter_succ.
Qed.

Definition ud_rest (s : nat) : seq shrincs_slh_secret_address :=
  [seq a <- ud_hybrid_schedule s | ~~ ud_pred s a].

Lemma size_pblk s : size (ud_pblk s) = size ud_chains.
Proof. by rewrite /ud_pblk size_map. Qed.

Lemma size_block s : size (ud_block s) = size ud_chains.
Proof. by rewrite /ud_block size_map. Qed.

Lemma pblk_rest_disjoint s a : a \in ud_pblk s -> a \notin ud_rest s.
Proof.
move=> ha.
by rewrite /ud_rest mem_filter (ud_pblk_pred _ _ ha).
Qed.

Lemma ud_prev_addr_inj s ai bj :
  ud_prev_addr s ai = ud_prev_addr s bj -> ai = bj.
Proof.
rewrite /ud_prev_addr.
case: (s == 0) => e.
- have [h1 h2] := prf_address_inj _ _ _ _ e.
  by case: ai bj e h1 h2 => a i [b j] e /= -> ->.
- have [h1 [h2 _]] := ud_address_inj _ _ _ _ _ _ e.
  by case: ai bj e h1 h2 => a i [b j] e /= -> ->.
Qed.

Lemma uniq_pblk s : uniq (ud_pblk s).
Proof.
have inj : {in ud_chains &, injective (ud_prev_addr s)}.
{ move=> x y _ _ e.
  exact: ud_prev_addr_inj e. }
rewrite /ud_pblk (map_inj_in_uniq inj).
exact: ud_chains_uniq.
Qed.

Lemma drop_pblk_mem s k x :
  x \in drop k (ud_pblk s) ->
  exists y, y \in drop k ud_chains /\ x = ud_prev_addr s y.
Proof.
rewrite /ud_pblk -map_drop => /mapP [y hy ->].
by exists y.
Qed.

Lemma drop_index (T : eqType) (L : seq T) k y :
  uniq L -> k <= size L -> y \in drop k L -> k <= index y L.
Proof.
move=> hu hk hy.
have hu' := hu.
rewrite -(cat_take_drop k L) cat_uniq in hu'.
case/and3P: hu' => _ hdis _.
have hyt : y \notin take k L.
{ apply/negP => hin.
  move/hasPn: hdis => /(_ y hy).
  by rewrite hin. }
rewrite -(cat_take_drop k L) index_cat (negbTE hyt).
rewrite size_take.
case: ltnP => h.
- exact: leq_addr.
- have e : size L = k by apply/eqP; rewrite eqn_leq h hk.
  by rewrite e leq_addr.
Qed.

Lemma prev_lower_notin_drop s k (hk : k < size ud_chains) y :
  y \in ud_chains ->
  ud_layer y < ud_layer (nth ((0, 0, 0), 0) ud_chains k) ->
  ud_prev_addr s y \notin drop k (ud_pblk s).
Proof.
move=> hy hl.
apply/negP => hin.
have [y2 [hy2 e]] := drop_pblk_mem _ _ _ hin.
have eyy : y = y2 := ud_prev_addr_inj _ _ _ e.
rewrite -eyy in hy2.
have hkn : nth ((0, 0, 0), 0) ud_chains k \in ud_chains := mem_nth _ hk.
have hlt := chains_layer_order _ _ hy hkn hl.
rewrite (index_uniq _ hk ud_chains_uniq) in hlt.
have := drop_index _ _ _ _ ud_chains_uniq (ltnW hk) hy2.
by rewrite leqNgt hlt.
Qed.

Lemma prev_eq_prf s y a i :
  ud_prev_addr s y = shrincs_slh_wots_prf_address a i -> y = (a, i).
Proof.
rewrite /ud_prev_addr.
case hs0: (s == 0) => e.
- have [h1 h2] := prf_address_inj _ _ _ _ e.
  by case: y e h1 h2 => b j e /= -> ->.
- exfalso.
  have := congr1 ud_tag e.
  by rewrite /ud_tag /ud_address /shrincs_slh_wots_prf_address
    /shrincs_slh_address_of /=.
Qed.

Lemma prev_eq_ud s y a i n :
  ud_prev_addr s y = ud_address a i n -> y = (a, i).
Proof.
rewrite /ud_prev_addr.
case hs0: (s == 0) => e.
- exfalso.
  have := congr1 ud_tag e.
  by rewrite /ud_tag /ud_address /shrincs_slh_wots_prf_address
    /shrincs_slh_address_of /=.
- have [h1 [h2 _]] := ud_address_inj _ _ _ _ _ _ e.
  by case: y e h1 h2 => b j e /= -> ->.
Qed.

Lemma prf_lower_notin_drop s k (hk : k < size ud_chains) a i :
  a.1.1 < ud_layer (nth ((0, 0, 0), 0) ud_chains k) ->
  shrincs_slh_wots_prf_address a i \notin drop k (ud_pblk s).
Proof.
move=> hl.
apply/negP => hin.
have [y2 [hy2 e]] := drop_pblk_mem _ _ _ hin.
have eyy : y2 = (a, i) := prev_eq_prf _ _ _ _ (esym e).
have hym : y2 \in ud_chains := mem_drop hy2.
have hl2 : ud_layer y2 < ud_layer (nth ((0, 0, 0), 0) ud_chains k).
{ by rewrite eyy. }
have hnot := prev_lower_notin_drop s k hk y2 hym hl2.
by move: hnot; rewrite -e hin.
Qed.

Lemma ud_lower_notin_drop s k (hk : k < size ud_chains) a i n :
  a.1.1 < ud_layer (nth ((0, 0, 0), 0) ud_chains k) ->
  ud_address a i n \notin drop k (ud_pblk s).
Proof.
move=> hl.
apply/negP => hin.
have [y2 [hy2 e]] := drop_pblk_mem _ _ _ hin.
have eyy : y2 = (a, i) := prev_eq_ud _ _ _ _ _ (esym e).
have hym : y2 \in ud_chains := mem_drop hy2.
have hl2 : ud_layer y2 < ud_layer (nth ((0, 0, 0), 0) ud_chains k).
{ by rewrite eyy. }
have hnot := prev_lower_notin_drop s k hk y2 hym hl2.
by move: hnot; rewrite -e hin.
Qed.

Definition ud_t1 (s : nat) (kn : seq (bytes 16)) : shrincs_slh_secret_table :=
  keys_stack (ud_rest s) kn emptym.

Definition ud_kG (s : nat) (kn E : seq (bytes 16)) : shrincs_slh_secret_table :=
  keys_stack (ud_rest s) kn (keys_stack (ud_pblk s) E emptym).

Definition ud_Tk (s : nat) (kn E : seq (bytes 16)) (k : nat) :
    shrincs_slh_secret_table :=
  keys_stack (take k (ud_pblk s)) (take k E) (ud_t1 s kn).

Lemma fors_notin_pblk s a i :
  shrincs_slh_fors_prf_address a i \notin ud_pblk s.
Proof.
apply/negP => hin.
have hp := ud_pblk_pred _ _ hin.
move: hp; rewrite /ud_pred /ud_tag /shrincs_slh_fors_prf_address
  /shrincs_slh_address_of /=.
by case: (s == 0).
Qed.

Lemma Tk_below s kn E k (hk : k < size ud_chains) :
  size E = size (ud_pblk s) -> size kn = size (ud_rest s) ->
  below_agree (ud_Tk s kn E k) (ud_kG s kn E)
    (ud_layer (nth ((0, 0, 0), 0) ud_chains k)).
Proof.
move=> hE hkn.
have hd : forall a, a \in take k (ud_pblk s) -> a \notin ud_rest s.
{ move=> a ha.
  apply: pblk_rest_disjoint.
  exact: mem_take ha. }
split; last split.
- move=> a i hl.
  exact: (getm_take_stack (ud_pblk s) E kn (ud_rest s) k _ hE hkn hd
    (prf_lower_notin_drop s k hk a i hl)).
- move=> a i n hl.
  exact: (getm_take_stack (ud_pblk s) E kn (ud_rest s) k _ hE hkn hd
    (ud_lower_notin_drop s k hk a i n hl)).
- move=> a i.
  apply: (getm_take_stack (ud_pblk s) E kn (ud_rest s) k _ hE hkn hd).
  apply/negP => hin.
  move: (fors_notin_pblk s a i) => /negP; apply.
  exact: mem_drop hin.
Qed.

(** Selection: the pair is kept when the digit of the chain exceeds the leg. *)
Definition ud_sel (s : nat) (pp : bytes 16) (kn : seq (bytes 16))
    (acc : seq (bytes 16)) : bool :=
  let ai := nth ((0, 0, 0), 0) ud_chains (size acc) in
  let a := ai.1 in
  let T := ud_Tk s kn acc (size acc) in
  s < ud_digit (ud_msg s (ud_lookup T) T pp a.1.1
    (addn (muln a.1.2 (expn 2 slh_xmss_height)) a.2)) ai.2.

(** The first components of the swapped pairs satisfy the merge relation. *)
Definition ud_merged (s : nat) (pp : bytes 16) (kn E Xl Zl : seq (bytes 16)) :
    Prop :=
  forall k, k < size E ->
  nth (zeros 16) E k =
  if ud_sel s pp kn (take k E) then nth (zeros 16) Xl k else nth (zeros 16) Zl k.

Lemma digit_kG s pp kn E k (hk : k < size ud_chains) :
  size E = size (ud_pblk s) -> size kn = size (ud_rest s) ->
  let ai := nth ((0, 0, 0), 0) ud_chains k in
  let a := ai.1 in
  ud_digit (ud_msg s (ud_lookup (ud_Tk s kn E k)) (ud_Tk s kn E k) pp a.1.1
    (addn (muln a.1.2 (expn 2 slh_xmss_height)) a.2)) ai.2 =
  ud_digit (ud_msg s (ud_lookup (ud_kG s kn E)) (ud_kG s kn E) pp a.1.1
    (addn (muln a.1.2 (expn 2 slh_xmss_height)) a.2)) ai.2.
Proof.
move=> hE hkn /=.
have hb := Tk_below s kn E k hk hE hkn.
rewrite (@ud_msg_local s pp (ud_Tk s kn E k) (ud_kG s kn E) _ _ hb).
reflexivity.
Qed.

Lemma ud_sel_take s pp kn E k (hk : k < size E) :
  ud_sel s pp kn (take k E) =
  (s < ud_digit (ud_msg s (ud_lookup (ud_Tk s kn E k)) (ud_Tk s kn E k) pp
    (nth ((0, 0, 0), 0) ud_chains k).1.1.1
    (addn (muln (nth ((0, 0, 0), 0) ud_chains k).1.1.2 (expn 2 slh_xmss_height))
      (nth ((0, 0, 0), 0) ud_chains k).1.2))
    (nth ((0, 0, 0), 0) ud_chains k).2).
Proof.
rewrite /ud_sel.
have hs : size (take k E) = k by rewrite size_takel // ltnW.
rewrite hs.
have e : ud_Tk s kn (take k E) k = ud_Tk s kn E k.
{ by rewrite /ud_Tk take_takel. }
by rewrite e.
Qed.

Lemma sel_chain s pp kn E Xl Zl k :
  ud_merged s pp kn E Xl Zl -> k < size ud_chains ->
  size E = size ud_chains -> size kn = size (ud_rest s) ->
  let ai := nth ((0, 0, 0), 0) ud_chains k in
  let a := ai.1 in
  let d := ud_digit (ud_msg s (ud_lookup (ud_kG s kn E)) (ud_kG s kn E) pp a.1.1
    (addn (muln a.1.2 (expn 2 slh_xmss_height)) a.2)) ai.2 in
  (s < d -> nth (zeros 16) E k = nth (zeros 16) Xl k) /\
  (d <= s -> nth (zeros 16) E k = nth (zeros 16) Zl k).
Proof.
move=> hmerge hk hE hkn /=.
have hkE : k < size E by rewrite hE.
have hP : size E = size (ud_pblk s) by rewrite hE size_pblk.
have hm := hmerge k hkE.
rewrite (ud_sel_take s pp kn E k hkE) in hm.
rewrite (digit_kG s pp kn E k hk hP hkn) /= in hm.
split.
- move=> hd.
  by rewrite hd in hm.
- move=> hd.
  have : ~~ (s < ud_digit (ud_msg s (ud_lookup (ud_kG s kn E)) (ud_kG s kn E) pp
    (nth ((0, 0, 0), 0) ud_chains k).1.1.1
    (addn (muln (nth ((0, 0, 0), 0) ud_chains k).1.1.2
      (expn 2 slh_xmss_height)) (nth ((0, 0, 0), 0) ud_chains k).1.2))
    (nth ((0, 0, 0), 0) ud_chains k).2).
  { by rewrite -leqNgt. }
  move=> hn.
  by rewrite (negbTE hn) in hm.
Qed.

(** Lookups at the previous-position and next-block addresses of a chain. *)
Lemma nth_pblk s ai : ai \in ud_chains ->
  nth (ud_prev_addr s ai) (ud_pblk s) (index ai ud_chains) = ud_prev_addr s ai.
Proof.
move=> hi.
rewrite /ud_pblk (nth_map ai) ?index_mem //.
by rewrite nth_index.
Qed.

Lemma pblk_lookup s (E : seq (bytes 16)) base ai :
  ai \in ud_chains -> size E = size ud_chains ->
  getm (keys_stack (ud_pblk s) E base) (ud_prev_addr s ai) =
  Some (nth (zeros 16) E (index ai ud_chains)).
Proof.
move=> hi hE.
have hs : size E = size (ud_pblk s) by rewrite hE size_pblk.
have hj : index ai ud_chains < size (ud_pblk s).
{ by rewrite size_pblk index_mem. }
have := getm_stack_nth (ud_pblk s) E base (ud_prev_addr s ai) (zeros 16)
  (index ai ud_chains) (uniq_pblk s) hs hj.
by rewrite nth_pblk.
Qed.

Lemma nth_block n ai : ai \in ud_chains ->
  nth (ud_address ai.1 ai.2 n) (ud_block n) (index ai ud_chains) =
  ud_address ai.1 ai.2 n.
Proof.
move=> hi.
rewrite /ud_block (nth_map ai) ?index_mem //.
by rewrite nth_index.
Qed.

Lemma uniq_block n : uniq (ud_block n).
Proof.
have inj : {in ud_chains &, injective (fun ai : shrincs_slh_coord * nat =>
  ud_address ai.1 ai.2 n)}.
{ move=> x y _ _ e.
  have [h1 [h2 _]] := ud_address_inj _ _ _ _ _ _ e.
  by case: x y e h1 h2 => a i [b j] e /= -> ->. }
rewrite /ud_block (map_inj_in_uniq inj).
exact: ud_chains_uniq.
Qed.

Lemma block_lookup n (ys : seq (bytes 16)) base ai :
  ai \in ud_chains -> size ys = size ud_chains ->
  getm (keys_stack (ud_block n) ys base) (ud_address ai.1 ai.2 n) =
  Some (nth (zeros 16) ys (index ai ud_chains)).
Proof.
move=> hi hE.
have hs : size ys = size (ud_block n) by rewrite hE size_block.
have hj : index ai ud_chains < size (ud_block n).
{ by rewrite size_block index_mem. }
have := getm_stack_nth (ud_block n) ys base (ud_address ai.1 ai.2 n) (zeros 16)
  (index ai ud_chains) (uniq_block n) hs hj.
by rewrite nth_block.
Qed.

Lemma pblk_block_disjoint s x : x \in ud_pblk s -> x \notin ud_block s.+1.
Proof.
move=> hx.
apply/negP => hb.
have hp := ud_pblk_pred _ _ hx.
have h7 := ud_block_tag _ _ hb.
have hn := ud_block_pos _ _ hb.
move: hp; rewrite /ud_pred.
case: (s == 0).
- by rewrite /ud_tag in h7 *; rewrite h7.
- move/andP => [_ /eqP e].
  rewrite hn in e.
  exact: (n_Sn s (esym e)).
Qed.

(** The hidden world's answers: one hash of the hidden sample per chain. *)
Definition ud_ys (s : nat) (pp : bytes 16) (Xl : seq (bytes 16)) :
    seq (bytes 16) :=
  [seq shrincs_slh_sha256_hash pp
    (shrincs_slh_wots_hash_address c.1.1 c.1.2 s) [:: c.2]
  | c <- zip ud_chains Xl].

Lemma size_ys s pp Xl : size Xl = size ud_chains -> size (ud_ys s pp Xl) = size ud_chains.
Proof.
move=> h.
by rewrite /ud_ys size_map size_zip h minnn.
Qed.

Lemma nth_ys s pp Xl ai : ai \in ud_chains -> size Xl = size ud_chains ->
  nth (zeros 16) (ud_ys s pp Xl) (index ai ud_chains) =
  shrincs_slh_sha256_hash pp (shrincs_slh_wots_hash_address ai.1 ai.2 s)
    [:: nth (zeros 16) Xl (index ai ud_chains)].
Proof.
move=> hi hs.
have hj : index ai ud_chains < size (zip ud_chains Xl).
{ by rewrite size_zip hs minnn index_mem. }
rewrite /ud_ys (nth_map (ai, zeros 16)) //.
have hsz : size ud_chains = size Xl := esym hs.
rewrite (nth_zip ai (zeros 16) _ hsz).
by rewrite nth_index.
Qed.

Definition ud_kR (s : nat) (pp : bytes 16) (kn Zl Xl : seq (bytes 16)) :
    shrincs_slh_secret_table :=
  keys_stack (ud_block s.+1) (ud_ys s pp Xl)
    (keys_stack (ud_rest s) kn (keys_stack (ud_pblk s) Zl emptym)).

Section Premises.
Context (s : nat) (pp : bytes 16) (kn El Zl Xl : seq (bytes 16)).
Context (hEs : size El = size ud_chains) (hZs : size Zl = size ud_chains)
  (hXs : size Xl = size ud_chains) (hkn : size kn = size (ud_rest s)).

Let Ef (ai : shrincs_slh_coord * nat) := nth (zeros 16) El (index ai ud_chains).
Let Zf (ai : shrincs_slh_coord * nat) := nth (zeros 16) Zl (index ai ud_chains).

Lemma tab_hG ai : ai \in ud_chains ->
  getm (ud_kG s kn El) (ud_prev_addr s ai) = Some (Ef ai).
Proof.
move=> hi.
have hpb : ud_prev_addr s ai \in ud_pblk s.
{ by apply/mapP; exists ai. }
rewrite /ud_kG.
rewrite (getm_stack_out (ud_rest s) kn _ _ (pblk_rest_disjoint _ _ hpb)).
exact: (pblk_lookup s El _ ai hi hEs).
Qed.

Lemma tab_hR ai : ai \in ud_chains ->
  getm (ud_kR s pp kn Zl Xl) (ud_prev_addr s ai) = Some (Zf ai).
Proof.
move=> hi.
have hpb : ud_prev_addr s ai \in ud_pblk s.
{ by apply/mapP; exists ai. }
rewrite /ud_kR.
rewrite (getm_stack_out (ud_block s.+1) (ud_ys s pp Xl) _ _
  (pblk_block_disjoint _ _ hpb)).
rewrite (getm_stack_out (ud_rest s) kn _ _ (pblk_rest_disjoint _ _ hpb)).
exact: (pblk_lookup s Zl _ ai hi hZs).
Qed.

Lemma tab_hY ai : ai \in ud_chains ->
  getm (ud_kR s pp kn Zl Xl) (ud_address ai.1 ai.2 s.+1) =
  Some (shrincs_slh_sha256_hash pp (shrincs_slh_wots_hash_address ai.1 ai.2 s)
    [:: nth (zeros 16) Xl (index ai ud_chains)]).
Proof.
move=> hi.
rewrite /ud_kR (block_lookup s.+1 (ud_ys s pp Xl) _ ai hi (size_ys s pp Xl hXs)).
by rewrite (nth_ys s pp Xl ai hi hXs).
Qed.

Lemma tab_hT1 x : x \notin ud_pblk s -> x \notin ud_block s.+1 ->
  getm (ud_kR s pp kn Zl Xl) x = getm (ud_kG s kn El) x.
Proof.
move=> h1 h2.
rewrite /ud_kR (getm_stack_out (ud_block s.+1) (ud_ys s pp Xl) _ _ h2).
rewrite /ud_kG.
case hx: (x \in ud_rest s).
- exact: (getm_stack_in (ud_rest s) kn _ _ x hkn hx).
- have hn : x \notin ud_rest s by rewrite hx.
  rewrite (getm_stack_out (ud_rest s) kn _ _ hn).
  rewrite (getm_stack_out (ud_rest s) kn _ _ hn).
  rewrite (getm_stack_out (ud_pblk s) Zl _ _ h1).
  by rewrite (getm_stack_out (ud_pblk s) El _ _ h1).
Qed.

Lemma tab_hU a i n : (a, i) \notin ud_chains ->
  getm (ud_kG s kn El) (ud_address a i n) = None.
Proof.
move=> hn.
rewrite /ud_kG.
have hr : ud_address a i n \notin ud_rest s.
{ apply/negP => hin.
  move: hin; rewrite /ud_rest mem_filter => /andP [_ ho].
  by move: (ud_hybrid_schedule_override _ _ _ _ ho); rewrite (negbTE hn). }
have hp : ud_address a i n \notin ud_pblk s.
{ by rewrite ud_in_pblk (negbTE hn) andbF. }
rewrite (getm_stack_out (ud_rest s) kn _ _ hr).
by rewrite (getm_stack_out (ud_pblk s) El _ _ hp).
Qed.

Lemma tab_hUp a i : (a, i) \notin ud_chains ->
  getm (ud_kG s kn El) (shrincs_slh_wots_prf_address a i) = None.
Proof.
move=> hn.
rewrite /ud_kG.
have hr : shrincs_slh_wots_prf_address a i \notin ud_rest s.
{ apply/negP => hin.
  move: hin; rewrite /ud_rest mem_filter => /andP [_ ho].
  by move: (ud_hybrid_schedule_secret _ _ _ ho); rewrite (negbTE hn). }
have hp : shrincs_slh_wots_prf_address a i \notin ud_pblk s.
{ by rewrite prf_in_pblk (negbTE hn) andbF. }
rewrite (getm_stack_out (ud_rest s) kn _ _ hr).
by rewrite (getm_stack_out (ud_pblk s) El _ _ hp).
Qed.

End Premises.

Lemma fors_notin_block n a i :
  shrincs_slh_fors_prf_address a i \notin ud_block n.
Proof.
apply/negP => hb.
have h7 := ud_block_tag _ _ hb.
move: h7; by rewrite /ud_tag /shrincs_slh_fors_prf_address
  /shrincs_slh_address_of /=.
Qed.

Lemma ud_agree_tables s pk kn El Zl Xl :
  s < slh_chain_base.-1 ->
  size El = size ud_chains -> size Zl = size ud_chains ->
  size Xl = size ud_chains -> size kn = size (ud_rest s) ->
  ud_merged s pk.1 kn El Xl Zl ->
  ud_agree_full s (ud_kG s kn El) (ud_kR s pk.1 kn Zl Xl) pk.
Proof.
move=> hs hE hZ hX hkn hm.
have hT1 := tab_hT1 s pk.1 kn El Zl Xl hkn.
split => //.
- move=> a i.
  apply: hT1.
  + exact: fors_notin_pblk.
  + exact: fors_notin_block.
- have h0 := @all_agree_tables s pk.1 (ud_kG s kn El) (ud_kR s pk.1 kn Zl Xl) hs
    (fun ai => nth (zeros 16) El (index ai ud_chains))
    (fun ai => nth (zeros 16) Zl (index ai ud_chains))
    (fun ai => nth (zeros 16) Xl (index ai ud_chains)).
  have h1 := h0 hT1.
  have h2 := h1 (fun ai hi => tab_hG s kn El hE ai hi).
  have h3 := h2 (fun ai hi => tab_hR s pk.1 kn Zl Xl hZ ai hi).
  have h4 := h3 (fun ai hi => tab_hY s pk.1 kn Zl Xl hX ai hi).
  have h5 := h4 (fun a i n hn => tab_hU s kn El a i n hn).
  apply: h5.
  move=> ai hi /=.
  have hk : index ai ud_chains < size ud_chains by rewrite index_mem.
  have hsc := sel_chain s pk.1 kn El Xl Zl (index ai ud_chains) hm hk hE hkn.
  have hn : nth ((0, 0, 0), 0) ud_chains (index ai ud_chains) = ai :=
    nth_index _ hi.
  rewrite hn in hsc.
  exact: hsc.
Qed.
