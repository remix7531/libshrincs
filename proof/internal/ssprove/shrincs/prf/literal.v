(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.shrincs.prf.literal

    Literal key generation and signing agree with the shared-table model.
    The stateful counter uses the existing specification schedule bridge. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params shape games scheme instance
  prf.inputs bridge.model bridge.keygen bridge.sign bridge.oracles.
From Shrincs.internal.ssprove.slh Require Import params bridge.table bridge.endpoint.
From Shrincs.internal.ssprove.shrincs Require Import prf.literal_model prf.model
  prf.substitution prf.reduction.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

#[local] Open Scope nat_scope.

Definition shrincs_prf_literal_tree pp sl_root sf_root (sp : shrincs_setup) :
  shrincs_fxmss_state := (((pp, sl_root), sf_root), sp).

Lemma shrincs_prf_literal_keygen (pp ks kp : bytes 16) sp :
  shrincs_setup_valid sp ->
  shrincs_keygen [tuple of ks ++ kp ++ pp]
    (shrincs_fxmss_rom_structure (sp, zeros 16)) =
  match shrincs_prf_public_key pp sp.1 sp.2
      (shrincs_prf_real_table pp sp.1 sp.2 ks) with
  | Some pk => Some
      (shrincs_fxmss_rom_pack_secret
        (shrincs_prf_literal_tree pp (slice pk 16 16) (slice pk 32 16) sp) ks kp, pk)
  | None => None
  end.
Proof.
move=> hv.
rewrite /shrincs_prf_public_key (shrincs_prf_stateful_root pp sp.1 sp.2 ks hv)
  shrincs_fxmss_node_adapter.
rewrite /shrincs_keygen.
have [hks hkp hpp] := shrincs_fxmss_rom_public_key_slices ks kp pp.
rewrite hks hkp hpp.
have hsl := shrincs_prf_stateless_root_real pp sp.1 sp.2 ks.
set sl := slh.games.slh_model_root pp
  (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp sp.1 sp.2 ks)).
change (uint U32 SPHX_XMSS_HEIGHT) with (uint U32 slh_xmss_height).
change (uint U8 (SPHX_LAYER_COUNT - 1)) with (uint U8 4).
rewrite hsl.
fold sl.
change (slh.model.xmss.shrincs_slh_xmss_node shrincs_slh_table pp
  (shrincs_prf_stateless_keys pp (shrincs_prf_real_table pp sp.1 sp.2 ks))
  (4,0,0) slh_xmss_height 0) with sl.
rewrite /shrincs_fxmss_rom_structure.
cbn beta iota delta [fst snd nth tval].
change (nth (uint U8 0)
  [tuple if sp.1 then FXMSS_SHAPE_BALANCED else FXMSS_SHAPE_UNBALANCED; uint U8 sp.2] 0)
  with (if sp.1 then FXMSS_SHAPE_BALANCED else FXMSS_SHAPE_UNBALANCED).
change (nth (uint U8 0)
  [tuple if sp.1 then FXMSS_SHAPE_BALANCED else FXMSS_SHAPE_UNBALANCED; uint U8 sp.2] 1)
  with (uint U8 sp.2).
change (uint U8 FXMSS_HEIGHT) with (uint U8 255).
have hshape : (((if sp.1 then FXMSS_SHAPE_BALANCED else FXMSS_SHAPE_UNBALANCED)
  == FXMSS_SHAPE_UNBALANCED) ||
  ((if sp.1 then FXMSS_SHAPE_BALANCED else FXMSS_SHAPE_UNBALANCED)
  == FXMSS_SHAPE_BALANCED))%B = true by case: sp.1.
have hbal : ((if sp.1 then FXMSS_SHAPE_BALANCED else FXMSS_SHAPE_UNBALANCED)
  == FXMSS_SHAPE_BALANCED) = sp.1 by case: sp.1.
rewrite hshape hbal.
case hf: fxmss_node => [sf|]; last reflexivity.
clearbody sl.
have [_ hs hf'] := shrincs_fxmss_rom_public_key_slices pp sl sf.
rewrite hs hf'.
rewrite /shrincs_fxmss_rom_pack_secret /shrincs_prf_literal_tree
  /shrincs_fxmss_rom_structure.
reflexivity.
Qed.
