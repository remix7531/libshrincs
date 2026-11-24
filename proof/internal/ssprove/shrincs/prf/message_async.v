(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.message_async

    Sampling the shared message key at generation can be postponed until its
    first use. The asynchronous sampler is primed once and its first reply
    is retained for every later stateful or stateless randomizer. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment.
From SSProve.Crypt Require Import Async.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_prf_msg_key_loc := mkloc 3352 (None : option (bytes 16)).
Definition shrincs_prf_msg_async_locations : Locations :=
  unionm shrincs_prf_locations [fmap shrincs_prf_msg_key_loc].

Definition shrincs_prf_msg_prime : raw_code (bytes 16) :=
  _ ← (call [ PRIME ] : { 'unit ~> 'unit } tt) ;;
  ret (zeros 16).

Definition shrincs_prf_msg_async_randomizer (_ : bytes 16)
    (m : kh_M shrincs_khf_prf_msg) : raw_code (bytes 16) :=
  ko ← get shrincs_prf_msg_key_loc ;;
  k ← match ko with
      | Some k => ret k
      | None =>
          k ← (call [ TRIGGER ] : { 'unit ~> bytes 16 } tt) ;;
          #put shrincs_prf_msg_key_loc := Some k ;;
          ret k
      end ;;
  ret (kh_eval shrincs_khf_prf_msg k m).

Section AsyncExperiment.
Variable keys : bytes 16 -> shrincs_setup -> raw_code shrincs_prf_key_table.
Variable msgkey : raw_code (bytes 16).
Variable randomizer : bytes 16 -> kh_M shrincs_khf_prf_msg -> raw_code (bytes 16).
Variable vk : forall pp sp, ValidCode shrincs_prf_msg_async_locations
  (I_ASYNC 'unit (bytes 16)) (keys pp sp).
Variable vp : ValidCode shrincs_prf_msg_async_locations
  (I_ASYNC 'unit (bytes 16)) msgkey.
Variable vr : forall kp m, ValidCode shrincs_prf_msg_async_locations
  (I_ASYNC 'unit (bytes 16)) (randomizer kp m).

Definition shrincs_prf_msg_async_experiment (hedged : bool) (q_s q_h : nat) (bit : bool) :
    package (I_ASYNC 'unit (bytes 16)) shrincs_prf_interface.
Proof.
notypeclasses refine [package shrincs_prf_msg_async_locations;
  [ path_rom.GEN ] : { shrincs_setup ~> bytes 48 } (sp) {
    shrincs_prf_gen_body keys msgkey sp };
  [ path_rom.SIGN ] : { shrincs_message × 'bool ~> 'option shrincs_signature } (q) {
    shrincs_prf_sign_body randomizer hedged q_s q };
  [ path_rom.HASH ] : { fxmss_sf_hash_input ~> 'option (bytes 32) } (x) {
    path_rom.hash_body (shrincs_rom_scheme false) q_h x };
  [ path_rom.FORGE ] : { shrincs_message × shrincs_signature ~> 'bool } (c) {
    shrincs_prf_forge_body bit c }
].
ssprove_valid.
all: unfold shrincs_prf_gen_body, shrincs_prf_sign_body, shrincs_prf_forge_body,
  shrincs_prf_check_body, path_rom.hash_body, path_rom.optional_lookup,
  path_rom.shared_lookup.
all: ssprove_valid.
Defined.

End AsyncExperiment.

Lemma shrincs_prf_msg_prime_valid :
  ValidCode shrincs_prf_msg_async_locations (I_ASYNC 'unit (bytes 16))
    shrincs_prf_msg_prime.
Proof. rewrite /shrincs_prf_msg_prime; ssprove_valid. Qed.

Lemma shrincs_prf_msg_async_randomizer_valid kp m :
  ValidCode shrincs_prf_msg_async_locations (I_ASYNC 'unit (bytes 16))
    (shrincs_prf_msg_async_randomizer kp m).
Proof. rewrite /shrincs_prf_msg_async_randomizer; ssprove_valid. Qed.

Definition shrincs_R_prf_msg_async (hedged : bool) (q_s q_h : nat) (bit : bool) :
    package (I_ASYNC 'unit (bytes 16)) shrincs_prf_interface :=
  shrincs_prf_msg_async_experiment shrincs_prf_uniform_keys shrincs_prf_msg_prime
    shrincs_prf_msg_async_randomizer
    (shrincs_prf_uniform_keys_valid shrincs_prf_msg_async_locations
      (I_ASYNC 'unit (bytes 16)))
    shrincs_prf_msg_prime_valid shrincs_prf_msg_async_randomizer_valid
    hedged q_s q_h bit.

Lemma shrincs_prf_msg_async_perfect :
  perfect (I_ASYNC 'unit (bytes 16))
    (EAGER (fun _ : unit => dBytes 16)) (LAZY (fun _ : unit => dBytes 16)).
Proof.
apply ASYNC_perfect.
exact: (fun _ => dBytes_lossless 16).
Qed.

Lemma shrincs_R_prf_msg_async_gen hedged q_s q_h bit sp :
  resolve (shrincs_R_prf_msg_async hedged q_s q_h bit)
    (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp =
  shrincs_prf_gen_body shrincs_prf_uniform_keys shrincs_prf_msg_prime sp.
Proof.
change (@coerce_kleisli shrincs_setup shrincs_setup (bytes 48) (bytes 48) (fun sp =>
  shrincs_prf_gen_body shrincs_prf_uniform_keys shrincs_prf_msg_prime sp) sp =
  shrincs_prf_gen_body shrincs_prf_uniform_keys shrincs_prf_msg_prime sp).
by rewrite coerce_kleisliE.
Qed.

Lemma shrincs_R_prf_msg_async_sign hedged q_s q_h bit request :
  resolve (shrincs_R_prf_msg_async hedged q_s q_h bit)
    (mkopsig path_rom.SIGN (shrincs_message × 'bool) ('option shrincs_signature)) request =
  shrincs_prf_sign_body shrincs_prf_msg_async_randomizer hedged q_s request.
Proof.
change (@coerce_kleisli (shrincs_message × 'bool) (shrincs_message × 'bool)
  ('option shrincs_signature) ('option shrincs_signature) (fun q =>
  shrincs_prf_sign_body shrincs_prf_msg_async_randomizer hedged q_s q) request =
  shrincs_prf_sign_body shrincs_prf_msg_async_randomizer hedged q_s request).
by rewrite coerce_kleisliE.
Qed.

Lemma shrincs_R_prf_msg_async_hash hedged q_s q_h bit x :
  resolve (shrincs_R_prf_msg_async hedged q_s q_h bit)
    (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) x =
  path_rom.hash_body (shrincs_rom_scheme false) q_h x.
Proof.
change (@coerce_kleisli fxmss_sf_hash_input fxmss_sf_hash_input
  ('option (bytes 32)) ('option (bytes 32)) (fun x => path_rom.hash_body (shrincs_rom_scheme false) q_h x) x =
  path_rom.hash_body (shrincs_rom_scheme false) q_h x).
by rewrite coerce_kleisliE.
Qed.

Lemma shrincs_R_prf_msg_async_forge hedged q_s q_h bit candidate :
  resolve (shrincs_R_prf_msg_async hedged q_s q_h bit)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate =
  shrincs_prf_forge_body bit candidate.
Proof.
change (@coerce_kleisli (shrincs_message × shrincs_signature) (shrincs_message × shrincs_signature)
  'bool 'bool (fun c => shrincs_prf_forge_body bit c) candidate = shrincs_prf_forge_body bit candidate).
by rewrite coerce_kleisliE.
Qed.

Definition shrincs_prf_erase_message_key (st : shrincs_prf_state) : shrincs_prf_state :=
  (st.1, (zeros 16, st.2.2)).

Definition shrincs_prf_msg_eager_private : Locations :=
  [fmap shrincs_prf_st_loc; shrincs_prf_msg_key_loc; eager_loc (bytes 16)].

Definition shrincs_prf_msg_eager_rel (st0 st1 : option shrincs_prf_state)
    (cached pending : option (bytes 16)) : Prop :=
  st1 = omap shrincs_prf_erase_message_key st0 /\
  match st0 with
  | None => cached = None /\ pending = None
  | Some st => cached = Some st.2.1 \/ (cached = None /\ pending = Some st.2.1)
  end.

Definition shrincs_prf_msg_eager_inv : precond :=
  heap_ignore shrincs_prf_msg_eager_private ⋊
    rel_app [:: (lhs, shrincs_prf_st_loc); (rhs, shrincs_prf_st_loc);
      (rhs, shrincs_prf_msg_key_loc); (rhs, eager_loc (bytes 16))]
      shrincs_prf_msg_eager_rel.

From Shrincs.internal.ssprove.shrincs Require Import prf.reduction.

Lemma shrincs_prf_msg_eager_invariant hedged q_s q_h bit :
  Invariant (loc (shrincs_sampledkey_game hedged q_s q_h bit))
    (unionm (loc (shrincs_R_prf_msg_async hedged q_s q_h bit))
      (loc (EAGER (fun _ : unit => dBytes 16)))) shrincs_prf_msg_eager_inv.
Proof.
rewrite /shrincs_prf_msg_eager_inv.
ssprove_invariant.
by rewrite /shrincs_prf_msg_eager_rel /rel_empty /=.
Qed.

(* Unfolding dependent heap values made the GEN-state rewrite exceed the
   MCP timeout. Keep the heap primitives folded while rewriting their laws. *)
Local Opaque get_heap set_heap.

Lemma shrincs_prf_msg_eager_put (l : Location) (v : l) :
  l.1 \notin [:: shrincs_prf_st_loc.1; shrincs_prf_msg_key_loc.1;
    (eager_loc (bytes 16)).1] ->
  put_pre_cond l v shrincs_prf_msg_eager_inv.
Proof.
move=> hl.
rewrite /shrincs_prf_msg_eager_inv.
apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
apply: put_pre_cond_rel_app.
move: hl; rewrite /= !in_cons !orbF.
by case: (l.1 == 3350); case: (l.1 == 3352); case: (l.1 == 53).
Qed.

Lemma shrincs_prf_msg_eager_consume st s0 s1 :
  shrincs_prf_msg_eager_inv (s0,s1) ->
  get_heap s0 shrincs_prf_st_loc = Some st ->
  shrincs_prf_msg_eager_inv
    (s0, set_heap (set_heap s1 (eager_loc (bytes 16)) None)
      shrincs_prf_msg_key_loc (Some st.2.1)).
Proof.
move=> [hi hr] hs; split.
- do 2 (apply: heap_ignore_set_r; first by rewrite /shrincs_prf_msg_eager_private !domm_set !in_fset1U /=).
  exact: hi.
- rewrite /rel_app /get_side /= /shrincs_prf_msg_eager_rel in hr *.
  rewrite hs get_set_heap_eq.
  rewrite -> (get_set_heap_neq _ shrincs_prf_msg_key_loc _ shrincs_prf_st_loc ltac:(reflexivity)).
  rewrite -> (get_set_heap_neq _ (eager_loc (bytes 16)) _ shrincs_prf_st_loc ltac:(reflexivity)).
  split; last by left.
  by case: hr; rewrite hs.
Qed.

Lemma shrincs_prf_msg_eager_gen_state (st : shrincs_prf_state) s0 s1 :
  heap_ignore shrincs_prf_msg_eager_private (s0,s1) ->
  get_heap s1 shrincs_prf_msg_key_loc = None ->
  shrincs_prf_msg_eager_inv
    (set_heap s0 shrincs_prf_st_loc (Some st),
     set_heap (set_heap s1 (eager_loc (bytes 16)) (Some st.2.1))
       shrincs_prf_st_loc (Some (shrincs_prf_erase_message_key st))).
Proof.
move=> hi hk; split.
- apply: heap_ignore_set_l; first by rewrite /shrincs_prf_msg_eager_private !domm_set !in_fset1U /=.
  do 2 (apply: heap_ignore_set_r; first by rewrite /shrincs_prf_msg_eager_private !domm_set !in_fset1U /=).
  exact: hi.
- cbv beta iota delta [rel_app get_side fst snd].
  rewrite -> (get_set_heap_eq s0 shrincs_prf_st_loc (Some st)).
  rewrite -> (get_set_heap_eq _ shrincs_prf_st_loc (Some (shrincs_prf_erase_message_key st))).
  rewrite -> (get_set_heap_neq _ shrincs_prf_st_loc _ shrincs_prf_msg_key_loc ltac:(reflexivity)).
  rewrite -> (get_set_heap_neq _ (eager_loc (bytes 16)) _ shrincs_prf_msg_key_loc ltac:(reflexivity)).
  rewrite -> (get_set_heap_neq _ shrincs_prf_st_loc _ (eager_loc (bytes 16)) ltac:(reflexivity)).
  rewrite -> (get_set_heap_eq _ (eager_loc (bytes 16)) (Some st.2.1)).
  rewrite hk.
  split; first reflexivity.
  by right.
Qed.

Lemma shrincs_prf_msg_prime_eager :
  code_link shrincs_prf_msg_prime (EAGER (fun _ : unit => dBytes 16)) =
  (kp ← dBytes 16 ;; #put (eager_loc (bytes 16)) := Some kp ;; ret (zeros 16)).
Proof.
rewrite /shrincs_prf_msg_prime /EAGER /resolve /=.
rewrite /resolve /= coerce_kleisliE.
change (((kp ← dBytes 16 ;; #put (eager_loc (bytes 16)) := Some kp ;; ret tt) ;;
  ret (zeros 16)) =
  (kp ← dBytes 16 ;; #put (eager_loc (bytes 16)) := Some kp ;; ret (zeros 16))).
by rewrite !bind_assoc.
Qed.

Lemma shrincs_prf_msg_eager_state s0 s1 :
  shrincs_prf_msg_eager_inv (s0,s1) ->
  get_heap s1 shrincs_prf_st_loc =
    omap shrincs_prf_erase_message_key (get_heap s0 shrincs_prf_st_loc).
Proof. by move=> [_ hr]; case: hr. Qed.

Lemma shrincs_prf_msg_eager_key st s0 s1 :
  shrincs_prf_msg_eager_inv (s0,s1) -> get_heap s0 shrincs_prf_st_loc = Some st ->
  get_heap s1 shrincs_prf_msg_key_loc = Some st.2.1 \/
    (get_heap s1 shrincs_prf_msg_key_loc = None /\
      get_heap s1 (eager_loc (bytes 16)) = Some st.2.1).
Proof.
move=> [_ hr] hs.
rewrite /rel_app /get_side /= /shrincs_prf_msg_eager_rel hs in hr.
by case: hr.
Qed.

Lemma shrincs_prf_msg_eager_update st st' s0 s1 :
  shrincs_prf_msg_eager_inv (s0,s1) -> get_heap s0 shrincs_prf_st_loc = Some st ->
  st'.2.1 = st.2.1 ->
  shrincs_prf_msg_eager_inv
    (set_heap s0 shrincs_prf_st_loc (Some st'),
     set_heap s1 shrincs_prf_st_loc (Some (shrincs_prf_erase_message_key st'))).
Proof.
move=> hi hs hk.
have hkey := shrincs_prf_msg_eager_key st s0 s1 hi hs.
split.
- apply: heap_ignore_set_l; first by rewrite /shrincs_prf_msg_eager_private !domm_set !in_fset1U /=.
  apply: heap_ignore_set_r; first by rewrite /shrincs_prf_msg_eager_private !domm_set !in_fset1U /=.
  exact: (proj1 hi).
- cbv beta iota delta [rel_app get_side fst snd].
  rewrite -> (get_set_heap_eq s0 shrincs_prf_st_loc (Some st')).
  rewrite -> (get_set_heap_eq s1 shrincs_prf_st_loc (Some (shrincs_prf_erase_message_key st'))).
  rewrite -> (get_set_heap_neq _ shrincs_prf_st_loc _ shrincs_prf_msg_key_loc ltac:(reflexivity)).
  rewrite -> (get_set_heap_neq _ shrincs_prf_st_loc _ (eager_loc (bytes 16)) ltac:(reflexivity)).
  split; first reflexivity.
  by rewrite hk.
Qed.


Lemma r_shrincs_prf_msg_eager_gen
    (keys : bytes 16 -> shrincs_setup -> raw_code shrincs_prf_key_table)
    (vk : forall pp sp, ValidCode emptym [interface] (keys pp sp)) sp :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_eager_inv (s0,s1) ⦄
    shrincs_prf_gen_body keys (dBytes 16) sp
    ≈ code_link (shrincs_prf_gen_body keys shrincs_prf_msg_prime sp)
        (EAGER (fun _ : unit => dBytes 16))
    ⦃ fun '(pk0,s0) '(pk1,s1) => pk0=pk1 /\ shrincs_prf_msg_eager_inv (s0,s1) ⦄.
Proof.
rewrite /shrincs_prf_gen_body.
cbn [code_link bind].
fold @code_link.
rewrite code_link_assertD.
eapply r_assertD; first by [].
move=> hv _.
eapply (@r_get_remember_lhs _ _ shrincs_prf_st_loc _ _ shrincs_prf_msg_eager_inv _) => sto.
eapply (r_get_rhs_known shrincs_prf_st_loc (omap shrincs_prf_erase_message_key sto)).
{ move=> s0 s1 [hi hs].
  change (get_heap s0 shrincs_prf_st_loc = sto) in hs.
  by rewrite (shrincs_prf_msg_eager_state s0 s1 hi) hs. }
fold @code_link.
rewrite code_link_assertD.
case: sto => [st|].
- eapply r_assertD; first by [].
  by discriminate.
- eapply r_assertD; first by [].
  move=> _ _.
  eapply r_get_remember_lhs => done.
  eapply (r_get_rhs_known path_rom.ps_done_loc done).
  { move=> s0 s1 [[[hi hr] hs] hd].
    have he := hi path_rom.ps_done_loc (ltac:(fmap_solve)).
    change (get_heap s0 path_rom.ps_done_loc = done) in hd.
    by rewrite -he hd. }
  fold @code_link.
  rewrite code_link_assertD.
  eapply r_assertD; first by [].
  move=> hd _.
  set genrel := fun '(s0,s1) => heap_ignore shrincs_prf_msg_eager_private (s0,s1) /\
    get_heap s1 shrincs_prf_msg_key_loc = None.
  eapply rpre_weaken_rule with (pre := genrel); last first.
  { move=> s0 s1 [[[hi hr] hs] _]; split; first exact: hi.
    change (get_heap s0 shrincs_prf_st_loc = None) in hs.
    cbv beta iota delta [rel_app get_side fst snd] in hr.
    rewrite /shrincs_prf_msg_eager_rel hs in hr.
    exact: (proj1 (proj2 hr)). }
  rewrite code_link_bind (code_link_scheme _ _ _ _ (prog_valid (dBytes 16))).
  eapply r_scheme_bind; first exact: prog_valid.
  move=> pp.
  rewrite code_link_bind (code_link_scheme _ _ _ _ (vk pp sp)).
  eapply r_scheme_bind; first exact: vk.
  move=> table.
  rewrite code_link_bind shrincs_prf_msg_prime_eager (bind_assoc (dBytes 16)).
  eapply r_scheme_bind; first exact: prog_valid.
  move=> kp.
  cbn [bind code_link].
  eapply rpre_weaken_rule with (pre := fun '(s0,s1) => genrel (s0,s1)); last by [].
  apply r_put_rhs.
  case hp: (model.shrincs_prf_public_key pp sp.1 sp.2 table) => [pk|].
  + cbn [code_link].
    apply r_put_lhs.
    apply r_put_rhs.
    apply r_ret.
    move=> s0 s1 [u [[v [[w [[hi hk] ->]] ->]] ->]].
    split; first reflexivity.
    exact: (shrincs_prf_msg_eager_gen_state (table, (kp, (pk, (sp, 0)))) _ _ hi hk).
  + cbn [code_link].
    apply r_fail.
Qed.

Lemma r_shrincs_prf_msg_eager_randomizer (st : shrincs_prf_state) m :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_eager_inv (s0,s1) /\
      get_heap s0 shrincs_prf_st_loc = Some st ⦄
    shrincs_prf_keyed_randomizer st.2.1 m
    ≈ code_link (shrincs_prf_msg_async_randomizer (zeros 16) m)
        (EAGER (fun _ : unit => dBytes 16))
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\
      shrincs_prf_msg_eager_inv (s0,s1) /\ get_heap s0 shrincs_prf_st_loc = Some st ⦄.
Proof.
rewrite /shrincs_prf_keyed_randomizer /shrincs_prf_msg_async_randomizer.
cbn [code_link bind].
eapply (@r_get_remember_rhs _ _ shrincs_prf_msg_key_loc _ _
  (fun '(s0,s1) => shrincs_prf_msg_eager_inv (s0,s1) /\
    get_heap s0 shrincs_prf_st_loc = Some st) _) => ko.
case: ko => [k|].
- cbn [bind code_link].
  apply r_ret.
  move=> s0 s1 [[hi hs] hk].
  change (get_heap s1 shrincs_prf_msg_key_loc = Some k) in hk.
  have he := shrincs_prf_msg_eager_key st s0 s1 hi hs.
  rewrite hk in he.
  case: he => [[he]|[he _]]; last discriminate.
  by subst k; split.
- cbn [bind code_link].
  rewrite /EAGER /resolve /= coerce_kleisliE.
  cbn [bind].
  eapply (r_get_rhs_known (eager_loc (bytes 16)) (Some st.2.1)).
  { move=> s0 s1 [[hi hs] hk].
    change (get_heap s1 shrincs_prf_msg_key_loc = None) in hk.
    have he := shrincs_prf_msg_eager_key st s0 s1 hi hs.
    rewrite hk in he.
    case: he => [he|[_ he]]; first discriminate.
    exact he. }
  cbn [bind assertD getSome].
  apply r_put_rhs.
  apply r_put_rhs.
  apply r_ret.
  move=> s0 s1 [u [[v [[[hi hs] hk] ->]] ->]].
  split; first reflexivity.
  split; last exact hs.
  exact: shrincs_prf_msg_eager_consume hi hs.
Qed.

Lemma r_shrincs_prf_msg_eager_sign hedged q_s request :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_eager_inv (s0,s1) ⦄
    shrincs_prf_sign_body shrincs_prf_keyed_randomizer hedged q_s request
    ≈ code_link
        (shrincs_prf_sign_body shrincs_prf_msg_async_randomizer hedged q_s request)
        (EAGER (fun _ : unit => dBytes 16))
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_eager_inv (s0,s1) ⦄.
Proof.
rewrite /shrincs_prf_sign_body.
cbn [code_link bind].
eapply (@r_get_remember_lhs _ _ shrincs_prf_st_loc _ _ shrincs_prf_msg_eager_inv _) => sto.
eapply (r_get_rhs_known shrincs_prf_st_loc (omap shrincs_prf_erase_message_key sto)).
{ move=> s0 s1 [hi hs].
  change (get_heap s0 shrincs_prf_st_loc = sto) in hs.
  by rewrite (shrincs_prf_msg_eager_state s0 s1 hi) hs. }
fold @code_link.
rewrite code_link_assertD.
eapply r_assertD; first by move=> [s0 s1] hi; case: sto hi.
move=> hsto hsto'.
case: sto hsto hsto' => [st|] hsto hsto'; last discriminate.
eapply r_get_remember_lhs => done.
eapply (r_get_rhs_known path_rom.ps_done_loc done).
{ move=> s0 s1 [[[hi hr] hs] hd].
  have he := hi path_rom.ps_done_loc (ltac:(fmap_solve)).
  change (get_heap s0 path_rom.ps_done_loc = done) in hd.
  by rewrite -he hd. }
fold @code_link.
rewrite code_link_assertD.
eapply r_assertD; first by [].
move=> hd _.
eapply r_get_remember_lhs => count.
eapply (r_get_rhs_known path_rom.ps_scnt_loc count).
{ move=> s0 s1 [[[[hi hr] hs] hd'] hc].
  have he := hi path_rom.ps_scnt_loc (ltac:(fmap_solve)).
  change (get_heap s0 path_rom.ps_scnt_loc = count) in hc.
  by rewrite -he hc. }
fold @code_link.
rewrite code_link_assertD.
eapply r_assertD; first by [].
move=> hb _.
set signrel := shrincs_prf_msg_eager_inv ⋊ rem_lhs shrincs_prf_st_loc (Some st).
eapply rpre_weaken_rule with (pre := fun '(s0,s1) => signrel (s0,s1));
  last by move=> s0 s1 [[hi _] _].
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _)
  (cmd_put path_rom.ps_scnt_loc count.+1)); first apply cmd_put_preserve_pre.
{ apply: put_pre_cond_conj.
  - apply: shrincs_prf_msg_eager_put. by [].
  - apply: put_pre_cond_rem. by []. }
move=> [].
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ _ _ (cmd_get shrincs_prf_log_loc));
  first apply cmd_get_preserve_pre.
{ move=> s0 s1 [[hi hr] hs].
  exact: hi shrincs_prf_log_loc (ltac:(fmap_solve)). }
move=> log.
cbn [code_link bind].
eapply (@rsame_head_cmd_alt _ _ (fun _ => _) (fun _ => _)
  (cmd_put shrincs_prf_log_loc (request.1 :: log))); first apply cmd_put_preserve_pre.
{ apply: put_pre_cond_conj.
  - apply: shrincs_prf_msg_eager_put. by [].
  - apply: put_pre_cond_rem. by []. }
move=> [].
case hm: (fxmss_sf_message_valid request.1); last first.
{ cbn [code_link]. apply r_ret.
  by move=> s0 s1 [hi hs]; split. }
rewrite /signrel; clear signrel.
case: st hsto hsto' => [table [kp [pk [sp next]]]] hsto hsto'.
cbn [getSome shrincs_prf_erase_message_key omap].
case hp: request.2.
- fold @code_link.
  rewrite code_link_bind (code_link_scheme _ _ _ _
    (prog_valid (message.shrincs_prf_msg_randomness hedged (slice pk 0 16)))).
  eapply r_scheme_bind; first exact: prog_valid.
  move=> random.
  rewrite code_link_bind.
  eapply r_bind with (mid := fun '(y0,s0) '(y1,s1) => y0=y1 /\
    shrincs_prf_msg_eager_inv (s0,s1) /\
    get_heap s0 shrincs_prf_st_loc = Some (table,(kp,(pk,(sp,next))))).
  + exact: (r_shrincs_prf_msg_eager_randomizer (table,(kp,(pk,(sp,next))))).
  + move=> y0 y1. cbn [code_link]. apply r_ret.
    by move=> s0 s1 [-> [hi hs]]; split.
- case ha: (shape.shrincs_fxmss_select_leaf sp.1 sp.2 next) => [a|]; last first.
  { cbn [code_link].
    rewrite /getSome /omap /shrincs_prf_erase_message_key /obind /oapp.
    cbn [fst snd].
    rewrite ha.
    cbn [code_link]. apply r_ret.
    by move=> s0 s1 [hi hs]; split. }
  cbn [code_link bind getSome omap obind oapp shrincs_prf_erase_message_key fst snd].
  rewrite ha.
  cbn [code_link bind].
  apply r_put_lhs.
  apply r_put_rhs.
  eapply rpre_weaken_rule with (pre := fun '(s0,s1) =>
    shrincs_prf_msg_eager_inv (s0,s1) /\
    get_heap s0 shrincs_prf_st_loc = Some (table,(kp,(pk,(sp,next.+1))))); last first.
  { move=> s0 s1 [u [[v [[hi hs] ->]] ->]].
    split; last exact: get_set_heap_eq.
    exact (@shrincs_prf_msg_eager_update (table,(kp,(pk,(sp,next))))
      (table,(kp,(pk,(sp,next.+1)))) v u hi hs erefl). }
  fold @code_link.
  rewrite code_link_bind.
  eapply r_bind with (mid := fun '(y0,s0) '(y1,s1) => y0=y1 /\
    shrincs_prf_msg_eager_inv (s0,s1) /\
    get_heap s0 shrincs_prf_st_loc = Some (table,(kp,(pk,(sp,next.+1))))).
  + exact: (r_shrincs_prf_msg_eager_randomizer (table,(kp,(pk,(sp,next.+1))))).
  + move=> y0 y1.
    apply rpre_hypothesis_rule => s0 s1 [he [hi hs]].
    subst y0.
    eapply rpre_weaken_rule with (pre := fun '(t0,t1) => shrincs_prf_msg_eager_inv (t0,t1));
      last by move=> t0 t1 [/= -> ->].
    lazymatch goal with |- context [code_link ?c ?p] =>
      have vc : ValidCode [fmap shrincs_prf_rom_loc] [interface] c
        by (unfold path_rom.shared_lookup; ssprove_valid) end.
    rewrite (code_link_scheme _ _ _ _ vc).
    apply: (r_reflexivity_alt shrincs_prf_msg_eager_inv _ vc).
    * move=> l hl t0 t1 [he hr].
      apply: he. by fmap_invert hl; fmap_solve.
    * move=> l v hl. apply: shrincs_prf_msg_eager_put. by fmap_invert hl.
Qed.

Lemma r_shrincs_prf_msg_eager_hash q_h x :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_eager_inv (s0,s1) ⦄
    path_rom.hash_body (shrincs_rom_scheme false) q_h x
    ≈ code_link (path_rom.hash_body (shrincs_rom_scheme false) q_h x)
        (EAGER (fun _ : unit => dBytes 16))
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_eager_inv (s0,s1) ⦄.
Proof.
have vc : ValidCode [fmap path_rom.ps_done_loc; path_rom.ps_hcnt_loc;
    shrincs_prf_rom_loc] [interface] (path_rom.hash_body (shrincs_rom_scheme false) q_h x)
  by (unfold path_rom.hash_body, path_rom.shared_lookup; ssprove_valid).
rewrite (code_link_scheme _ _ _ _ vc).
apply: (r_reflexivity_alt shrincs_prf_msg_eager_inv _ vc).
- move=> l hl s0 s1 [hi hr]. apply: hi. by fmap_invert hl; fmap_solve.
- move=> l v hl. apply: shrincs_prf_msg_eager_put. by fmap_invert hl.
Qed.

Lemma r_shrincs_prf_msg_eager_forge bit candidate :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_msg_eager_inv (s0,s1) ⦄
    shrincs_prf_forge_body bit candidate
    ≈ code_link (shrincs_prf_forge_body bit candidate)
        (EAGER (fun _ : unit => dBytes 16))
    ⦃ fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_eager_inv (s0,s1) ⦄.
Proof.
rewrite /shrincs_prf_forge_body /shrincs_prf_check_body.
cbn [bind code_link].
eapply (@r_get_remember_lhs _ _ shrincs_prf_st_loc _ _ shrincs_prf_msg_eager_inv _) => sto.
eapply (r_get_rhs_known shrincs_prf_st_loc (omap shrincs_prf_erase_message_key sto)).
{ move=> s0 s1 [hi hs].
  change (get_heap s0 shrincs_prf_st_loc = sto) in hs.
  by rewrite (shrincs_prf_msg_eager_state s0 s1 hi) hs. }
fold @code_link.
rewrite code_link_bind.
eapply r_bind with (mid := fun '(y0,s0) '(y1,s1) => y0=y1 /\ shrincs_prf_msg_eager_inv (s0,s1)).
- rewrite code_link_assertD.
  eapply r_assertD; first by move=> [s0 s1] hi; case: sto hi.
  move=> hsto hsto'.
  case: sto hsto hsto' => [st|] hsto hsto'; last discriminate.
  eapply rpre_weaken_rule with (pre := fun '(s0,s1) => shrincs_prf_msg_eager_inv (s0,s1));
    last by move=> s0 s1 [hi _].
  rewrite /getSome /omap /obind /oapp /shrincs_prf_erase_message_key.
  cbn [fst snd].
  lazymatch goal with |- context [code_link ?c ?p] =>
    have vc : ValidCode [fmap path_rom.ps_done_loc; shrincs_prf_log_loc;
      shrincs_prf_rom_loc] [interface] c
      by (unfold path_rom.optional_lookup, path_rom.shared_lookup; ssprove_valid) end.
  rewrite (code_link_scheme _ _ _ _ vc).
  apply: (r_reflexivity_alt shrincs_prf_msg_eager_inv _ vc).
  + move=> l hl s0 s1 [hi hr]. apply: hi. by fmap_invert hl; fmap_solve.
  + move=> l v hl. apply: shrincs_prf_msg_eager_put. by fmap_invert hl.
- move=> y0 y1. cbn [code_link]. apply r_ret.
  by move=> s0 s1 [-> hi]; split.
Qed.

Lemma shrincs_R_prf_msg_eager hedged q_s q_h bit :
  perfect shrincs_prf_interface (shrincs_sampledkey_game hedged q_s q_h bit)
    (shrincs_R_prf_msg_async hedged q_s q_h bit ∘
      EAGER (fun _ : unit => dBytes 16)).
Proof.
ssprove_share.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ shrincs_prf_msg_eager_inv).
- change (Invariant (loc (shrincs_sampledkey_game hedged q_s q_h bit))
    (unionm (loc (shrincs_R_prf_msg_async hedged q_s q_h bit))
      (loc (EAGER (fun _ : unit => dBytes 16)))) shrincs_prf_msg_eager_inv).
  exact: shrincs_prf_msg_eager_invariant.
- intros id S T arg has.
  fmap_invert has.
  + rewrite resolve_link /shrincs_sampledkey_game shrincs_prf_resolve_gen
      shrincs_R_prf_msg_async_gen.
    exact: (r_shrincs_prf_msg_eager_gen shrincs_prf_uniform_keys
      (shrincs_prf_uniform_keys_valid emptym [interface])).
  + rewrite resolve_link /shrincs_sampledkey_game shrincs_prf_resolve_sign
      shrincs_R_prf_msg_async_sign.
    exact: r_shrincs_prf_msg_eager_sign.
  + rewrite resolve_link /shrincs_sampledkey_game shrincs_prf_resolve_hash
      shrincs_R_prf_msg_async_hash.
    exact: r_shrincs_prf_msg_eager_hash.
  + rewrite resolve_link /shrincs_sampledkey_game shrincs_prf_resolve_forge
      shrincs_R_prf_msg_async_forge.
    exact: r_shrincs_prf_msg_eager_forge.
Qed.

Lemma shrincs_R_prf_msg_lazy hedged q_s q_h bit :
  perfect shrincs_prf_interface (shrincs_sampledkey_game hedged q_s q_h bit)
    (shrincs_R_prf_msg_async hedged q_s q_h bit ∘
      LAZY (fun _ : unit => dBytes 16)).
Proof.
eapply perfect_trans; first exact: shrincs_R_prf_msg_eager.
move=> A vA.
rewrite Adv_reduction.
exact: (shrincs_prf_msg_async_perfect _ (valid_adv_link vA)).
Qed.
