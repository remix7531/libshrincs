(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.lib.games.open_pre_bridge

    The run form of the sep-linked experiments of the OpenPRE bound. A
    separated experiment equals the plain-link run of the adversary code
    renamed apart from every game, so the couplings on the unrenamed
    locations apply. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.dspr
  games.open_pre games.open_pre_terminal games.open_pre_probability
  games.open_pre_average games.open_pre_events games.tcr_prefix
  games.tcr_run games.nominal_bridge games.open_pre_run
  toolkit.relational_rules.
From Shrincs Require Import games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

(** Code without oracle calls is not changed by linking. *)
Lemma code_link_nocall (L : Locations) (U : choice_type) (c : raw_code U)
    (vc : ValidCode L [interface] c) (P : raw_package) :
  code_link c P = c.
Proof.
elim: vc => [x|o x k ho vk ih|l k hl vk ih|l x k hl vk ih|op k vk ih] //=.
- by fmap_invert ho.
- congr getr.
  apply: functional_extensionality => y.
  exact: ih.
- by rewrite ih.
- congr sampler.
  apply: functional_extensionality => y.
  exact: ih.
Qed.

Section PrefixAssoc.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T)).

(** The empty-support SM-TCR prefix package is not moved by separation. *)
Lemma capture_raw :
  (open_pre_tcr.capture T encode target_class p ts : raw_package) =
  link (open_pre_dspr.R_capture T target_class p ts)
    (open_pre_tcr.R_prefix T encode).
Proof.
have hsup : support_set (open_pre_tcr.R_prefix T encode : raw_package) fset0.
{ have hs := has_support (open_pre_tcr.R_prefix T encode : nom_package).
  rewrite /= supp_empty_Location in hs.
  exact: hs. }
have hm : val (move (open_pre_dspr.R_capture T target_class p ts : nom_package)
    (open_pre_tcr.R_prefix T encode : nom_package)) =
  val (open_pre_tcr.R_prefix T encode : nom_package).
{ rewrite /move.
  have hr : forall q (A : nom_package), val (q ∙ A) = q ∙ (val A) :=
    fun _ _ => erefl.
  rewrite hr.
  apply: hsup.
  by move=> a; rewrite in_fset0. }
change (val ((open_pre_dspr.R_capture T target_class p ts : nom_package) ∘
  (open_pre_tcr.R_prefix T encode : nom_package))%sep =
  link (open_pre_dspr.R_capture T target_class p ts : raw_package)
    (open_pre_tcr.R_prefix T encode : raw_package)).
rewrite sep_linkE.
change (link (val (open_pre_dspr.R_capture T target_class p ts : nom_package))
  (val (move (open_pre_dspr.R_capture T target_class p ts : nom_package)
    (open_pre_tcr.R_prefix T encode : nom_package))) =
  link (open_pre_dspr.R_capture T target_class p ts : raw_package)
    (open_pre_tcr.R_prefix T encode : raw_package)).
rewrite hm.
reflexivity.
Qed.

(** The separated capture package answers the prefix calls like its
    capture component. *)
Lemma tcr_capture_op o x :
  fhas (open_pre.I_prefix T) o ->
  resolve (open_pre_tcr.R_capture T encode target_class p ts) o x =
  resolve (open_pre_tcr.capture T encode target_class p ts) o x.
Proof.
move=> ho.
fmap_invert ho.
all: simplify_linking; reflexivity.
Qed.

Lemma tcr_prefix_link_assoc (LA : Locations) (U : choice_type)
    (c : raw_code U) (vc : ValidCode LA (open_pre.I_prefix T) c)
    (G : raw_package) :
  code_link c (link (open_pre_tcr.R_capture T encode target_class p ts) G) =
  code_link (code_link c (open_pre_dspr.R_capture T target_class p ts))
    (link (open_pre_tcr.R_prefix T encode) G).
Proof.
elim: vc => [x|o x k ho vk ih|l k hl vk ih|l x k hl vk ih|op k vk ih];
  cbn [code_link].
- reflexivity.
- rewrite code_link_bind.
  apply: bind_cong; last first.
  { apply: functional_extensionality => b.
    exact: ih. }
  rewrite resolve_link tcr_capture_op // capture_raw resolve_link.
  by rewrite code_link_assoc.
- congr getr.
  apply: functional_extensionality => y.
  exact: ih.
- by rewrite ih.
- congr sampler.
  apply: functional_extensionality => y.
  exact: ih.
Qed.

(** The capture step of the SM-TCR reduction is the plain capture code. *)
Lemma tcr_ocap_resolve (a : nat * dspr.node) (G : raw_package) :
  code_link
    (resolve (open_pre_tcr.R_capture T encode target_class p ts)
      (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool)) a) G =
  ocap_code T ts a.
Proof.
have h1 : resolve (open_pre_tcr.R_capture T encode target_class p ts)
    (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool)) a =
  resolve (open_pre_tcr.capture T encode target_class p ts)
    (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool)) a
  by simplify_linking; reflexivity.
have hx : resolve (open_pre_dspr.R_capture T target_class p ts)
    (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool)) a =
  ocap_code T ts a
  by rewrite /resolve /= coerce_kleisliE.
have hv : ValidCode (open_pre.locations T) [interface] (ocap_code T ts a).
{ rewrite /ocap_code /open_pre.locations.
  ssprove_valid. }
rewrite h1 capture_raw resolve_link hx.
by rewrite !(code_link_nocall _ _ _ hv).
Qed.

(** The SM-TCR check, queried at the encoded candidate, is the plain check. *)
Lemma tcr_check_resolve (a : nat * dspr.node) :
  resolve (smtcr.SMTCR_game T target_class p true)
    (mkopsig smtcr.CHECK ('nat × th_M T) 'bool) (a.1, encode a.2) =
  tcr_check_code T encode a.
Proof.
rewrite /resolve /= coerce_kleisliE /tcr_check_code.
reflexivity.
Qed.

End PrefixAssoc.

Section Bridge.
Context (T : thf) (encode : dspr.node -> th_M T)
  (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T))
  (LA : Locations) (c : raw_code ('nat × dspr.node))
  (vc : ValidCode LA (open_pre.I_prefix T) c).

Let F := open_pre.canonical_forger T LA c vc.

Lemma canon_probability b pi :
  disj (pi ∙ (F : nom_package))
    (open_pre.G_open_pre T encode target_class p ts b : nom_package) ->
  Pr' (F ∘ open_pre.G_open_pre T encode target_class p ts b)%sep true =
  dfst (Pr_code (candidate ← code_link (pi ∙ c)
      (open_pre.G_open_pre T encode target_class p ts b) ;;
    open_pre.check_body T encode ts b candidate) empty_heap) true.
Proof.
move=> hd.
rewrite -{1}(@rename_alpha _ (F : nom_package) pi).
rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link.
rewrite -rename_resolve /F /open_pre.canonical_forger /resolve /=
  coerce_kleisliE mcode_bind code_link_bind.
cbn [rename rename_code_def code_link].
simplify_linking.
congr (dfst (Pr_code _ empty_heap) true).
apply: bind_cong; first reflexivity.
apply: functional_extensionality => candidate.
change (bind (open_pre.check_body T encode ts b candidate) (fun x => ret x) =
  open_pre.check_body T encode ts b candidate).
exact: bind_ret.
Qed.

Lemma dspr_forger_rename pi :
  pi ∙ (open_pre_dspr.forger T LA c vc : nom_package) =
  (open_pre_dspr.forger T (pi ∙ LA) (pi ∙ c) (mcode_valid (f := pi) vc) :
    nom_package).
Proof.
apply: eq_nom_package.
- by [].
- rewrite /= /rename /=.
  apply/eq_fmap => k.
  rewrite mapmE !setmE.
  case: (k == dspr.dspr.DRUN) => //=.
  rewrite /rename /=.
  congr (Some _).
  congr (mkdef _ _ _).
  apply: functional_extensionality => u.
  rewrite mcode_bind.
  by congr (bind _ _).
Qed.

(** The capture reduction with the adversary linked plainly, not separated. *)
Definition dspr_reduction_plain (LA' : Locations) (c' : raw_code ('nat × dspr.node))
    (vc' : ValidCode LA' (open_pre.I_prefix T) c')
    (hsep : fseparate LA' (open_pre.locations T)) :
    package (dspr.I_DSPR_prefix T) dspr.candidate_export.
Proof.
notypeclasses refine (mkpackage (unionm LA' (open_pre.locations T))
  (link (open_pre_dspr.forger T LA' c' vc')
    (open_pre_dspr.R_capture T target_class p ts)) _).
eapply valid_link_weak.
- exact: pack_valid (open_pre_dspr.forger T LA' c' vc').
- exact: pack_valid (open_pre_dspr.R_capture T target_class p ts).
- exact: fseparate_compat hsep.
- exact: fsubmapxx.
Defined.

Lemma dspr_reduction_alpha pi
    (hsep : fseparate (pi ∙ LA : Locations) (open_pre.locations T)) :
  alpha (open_pre_dspr.reduction T target_class p ts LA c vc : nom_package)
    (dspr_reduction_plain (pi ∙ LA) (pi ∙ c) (mcode_valid (f := pi) vc) hsep :
      nom_package).
Proof.
have e0 : (open_pre_dspr.reduction T target_class p ts LA c vc : nom_package) =
    (open_pre_dspr.forger T LA c vc ∘
      open_pre_dspr.R_capture T target_class p ts)%sep.
{ by apply: eq_nom_package. }
rewrite e0.
set Fn := (open_pre_dspr.forger T LA c vc : nom_package).
set R := (open_pre_dspr.R_capture T target_class p ts : nom_package).
have hd : disj (pi ∙ Fn) R.
{ rewrite -fseparate_disj.
  exact: hsep. }
rewrite -(@rename_alpha _ Fn pi).
rewrite -(share_link_sep_link hd).
have hF := dspr_forger_rename pi.
rewrite /Fn hF.
suff -> : share_link (open_pre_dspr.forger T (pi ∙ LA) (pi ∙ c)
    (mcode_valid (f := pi) vc) : nom_package) R =
  (dspr_reduction_plain (pi ∙ LA) (pi ∙ c) (mcode_valid (f := pi) vc) hsep :
    nom_package) by reflexivity.
apply: eq_nom_package.
- by [].
- by [].
Qed.

Lemma dspr_probability b pi
    (hsep : fseparate (pi ∙ LA : Locations) (open_pre.locations T))
    (hdspr : fseparate (pi ∙ LA : Locations) (dspr.locations T)) :
  Pr' (dspr.measure T (open_pre_dspr.reduction T target_class p ts LA c vc) ∘
    dspr.DSPR_game T encode target_class p b)%sep true =
  dfst (Pr_code
    (candidate ← code_link
       (code_link (pi ∙ c) (open_pre_dspr.R_capture T target_class p ts))
       (dspr.DSPR_game T encode target_class p b) ;;
     out ← code_link
       (resolve (open_pre_dspr.R_capture T target_class p ts)
         (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool))
         candidate)
       (dspr.DSPR_game T encode target_class p b) ;;
     dspr.check_body T encode b out) empty_heap) true.
Proof.
have ha := measure_alpha T _ _ (dspr_reduction_alpha pi hsep).
rewrite ha.
have hd : disj
    (dspr.measure T (dspr_reduction_plain (pi ∙ LA) (pi ∙ c)
      (mcode_valid (f := pi) vc) hsep) : nom_package)
    (dspr.DSPR_game T encode target_class p b : nom_package).
{ rewrite -fseparate_disj.
  have hod : fseparate (open_pre.locations T) (dspr.locations T)
    by rewrite /open_pre.locations /dspr.locations; fmap_solve.
  exact: fseparateUl _ _ _ hdspr hod. }
rewrite (measure_probability_disj T encode target_class p _ b hd).
congr (dfst (Pr_code _ empty_heap) true).
have hres : resolve (dspr_reduction_plain (pi ∙ LA) (pi ∙ c)
      (mcode_valid (f := pi) vc) hsep)
    (mkopsig dspr.DRUN 'unit ('nat × 'bool)) tt =
  code_link (resolve (open_pre_dspr.forger T (pi ∙ LA) (pi ∙ c)
      (mcode_valid (f := pi) vc))
    (mkopsig dspr.DRUN 'unit ('nat × 'bool)) tt)
    (open_pre_dspr.R_capture T target_class p ts)
  by exact: resolve_link.
rewrite hres.
have hf : resolve (open_pre_dspr.forger T (pi ∙ LA) (pi ∙ c)
      (mcode_valid (f := pi) vc))
    (mkopsig dspr.DRUN 'unit ('nat × 'bool)) tt =
  (candidate ← (pi ∙ c) ;;
   call [open_pre_dspr.OCAPTURE] : { 'nat × dspr.node ~> 'nat × 'bool }
     candidate)
  by rewrite /resolve /= coerce_kleisliE.
rewrite hf code_link_bind.
have hc : forall x, code_link
    (call [open_pre_dspr.OCAPTURE] : { 'nat × dspr.node ~> 'nat × 'bool } x)
    (open_pre_dspr.R_capture T target_class p ts) =
  resolve (open_pre_dspr.R_capture T target_class p ts)
    (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool)) x.
{ move=> x.
  cbn [code_link].
  exact: bind_ret. }
have hc' := functional_extensionality _ _ hc.
rewrite hc' code_link_bind bind_assoc.
reflexivity.
Qed.

(** The SM-TCR reduction run, with the adversary renamed apart. *)
Lemma tcr_probability pi
    (hsep : fseparate (pi ∙ LA : Locations) (open_pre.locations T))
    (hsm : fseparate (pi ∙ LA : Locations) (smtcr_locs T)) :
  Pr' (open_pre_tcr.reduction T encode target_class p ts LA c vc ∘
    smtcr.SMTCR_game T target_class p true)%sep true =
  dfst (Pr_code
    (candidate ← code_link
       (code_link (pi ∙ c) (open_pre_dspr.R_capture T target_class p ts))
       (link (open_pre_tcr.R_prefix T encode)
         (smtcr.SMTCR_game T target_class p true)) ;;
     tcr_term T encode ts candidate) empty_heap) true.
Proof.
set Ft := (open_pre_tcr.forger T encode LA c vc : nom_package).
set Rt := (open_pre_tcr.R_capture T encode target_class p ts : nom_package).
set G := (smtcr.SMTCR_game T target_class p true : nom_package).
have e0 : (open_pre_tcr.reduction T encode target_class p ts LA c vc :
    nom_package) = (Ft ∘ Rt)%sep.
{ by apply: eq_nom_package. }
rewrite e0 -sep_link_assoc.
have hRG : disj Rt G.
{ rewrite -fseparate_disj /Rt /G /=.
  rewrite sep_linkE /share_link /=.
  apply: fseparateUl.
  - rewrite /open_pre.locations; fmap_solve.
  - rewrite fseparate_disj /disj -supp_equi supp_empty_Location.
    rewrite fdisjoint_sym.
    apply/fdisjointP => a _.
    by rewrite /rename /= imfset0. }
rewrite -(share_link_sep_link hRG) -(@rename_alpha _ Ft pi).
have hd2 : disj (pi ∙ Ft) (share_link Rt G).
{ rewrite -fseparate_disj /Ft /Rt /G /=.
  apply: fseparateUr.
  - rewrite sep_linkE /share_link /=.
    apply: fseparateUr; first exact: hsep.
    rewrite fseparate_disj /disj -supp_equi supp_empty_Location.
    apply/fdisjointP => a _.
    by rewrite in_fset0.
  - exact: hsm. }
rewrite -(share_link_sep_link hd2).
rewrite /Pr' Pr_Pr_code.
have hl : forall A B : nom_package,
    val (share_link A B) = link (val A) (val B) := fun _ _ => erefl.
rewrite !hl resolve_link.
have hr : forall q (A : nom_package), val (q ∙ A) = q ∙ (val A) :=
  fun _ _ => erefl.
rewrite hr -rename_resolve.
have hf : resolve (open_pre_tcr.forger T encode LA c vc)
    RUN tt =
  (candidate ← c ;;
   _ ← call [open_pre_dspr.OCAPTURE] :
     { 'nat × dspr.node ~> 'nat × 'bool } candidate ;;
   call [smtcr.CHECK] : { 'nat × th_M T ~> 'bool }
     (candidate.1, encode candidate.2))
  by rewrite /resolve /= coerce_kleisliE.
rewrite hf mcode_bind.
cbn [rename rename_code_def].
rewrite code_link_bind.
rewrite (tcr_prefix_link_assoc T encode target_class p ts _ _ (pi ∙ c)
  (mcode_valid (f := pi) vc) (val G)).
congr (dfst (Pr_code _ empty_heap) true).
apply: bind_cong; first reflexivity.
apply: functional_extensionality => a.
rewrite mcode_bind.
cbn [rename rename_code_def code_link].
rewrite /tcr_term.
have hc1 : pi ∙ (call [open_pre_dspr.OCAPTURE] :
    { 'nat × dspr.node ~> 'nat × 'bool } a) =
  (call [open_pre_dspr.OCAPTURE] : { 'nat × dspr.node ~> 'nat × 'bool } a)
  by rewrite /rename /=.
have hc2 : pi ∙ (call [smtcr.CHECK] : { 'nat × th_M T ~> 'bool }
    (a.1, encode a.2)) =
  (call [smtcr.CHECK] : { 'nat × th_M T ~> 'bool } (a.1, encode a.2))
  by rewrite /rename /=.
rewrite hc1 hc2.
have hc : forall (o : opsig) (x : Choice.sort (src o)) (P : raw_package),
    code_link (opr o x (fun b => ret b)) P = resolve P o x.
{ move=> o x P.
  cbn [code_link].
  exact: bind_ret. }
rewrite code_link_bind.
rewrite (hc (mkopsig open_pre_dspr.OCAPTURE ('nat × dspr.node) ('nat × 'bool))
  a (val Rt ∘ val G)%pack).
rewrite (hc (mkopsig smtcr.CHECK ('nat × th_M T) 'bool)
  (a.1, encode a.2) (val Rt ∘ val G)%pack).
rewrite !resolve_link.
have hk : resolve Rt (mkopsig smtcr.CHECK ('nat × th_M T) 'bool)
    (a.1, encode a.2) =
  (call [smtcr.CHECK] : { 'nat × th_M T ~> 'bool } (a.1, encode a.2))
  by rewrite /Rt /open_pre_tcr.R_capture /resolve /= coerce_kleisliE.
rewrite hk (hc (mkopsig smtcr.CHECK ('nat × th_M T) 'bool)
  (a.1, encode a.2) (val G)).
rewrite (tcr_ocap_resolve T encode target_class p ts a (val G)).
rewrite /G (tcr_check_resolve T encode target_class p a).
reflexivity.
Qed.

End Bridge.
