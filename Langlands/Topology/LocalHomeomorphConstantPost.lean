import Langlands.Topology.LocalHomeomorphLocallyConstant
import Langlands.Topology.LocalHomeomorphRestriction
import Langlands.Shimura.Coefficients.SiteDirectImageConstant

/-! # Locally constant functions under postcomposition of local homeomorphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Shimura.Coefficients.SiteInverseImage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace TopCat.LocalHomeomorphOver

variable {X Y : TopCat.{u}} (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "T(" X ")" => topology X
set_option hygiene false in
local notation "L(" X ")" => locallyConstantSheaf X R
set_option hygiene false in
local notation "C(" X ")" => constantSheaf T(X) Mod
set_option hygiene false in
local notation "e(" X ")" => constantSheafLocallyConstantIso X R

private instance constantPost_hasSheafify (Z : TopCat.{u}) : HasSheafify T(Z) Mod :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (Opens.grothendieckTopology Z) T(Z) (opensInclusion Z)

/-- The locally constant section comparison extends the constant-presheaf map. -/
@[reassoc]
theorem constantSheafLocallyConstantIso_toSheafify (M : Mod) :
    toSheafify T(X) ((Functor.const X.LocalHomeomorphOverᵒᵖ).obj M) ≫ ((e(X)).hom.app M).hom =
      constToLocallyConstant X R M := by
  let P := presheafToSheaf T(X) Mod
  let a := constToLocallyConstant X R M
  change toSheafify T(X) _ ≫ (P.map a ≫ (sheafificationAdjunction T(X) Mod).counit.app
      ((L(X)).obj M)).hom = a
  rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, ← toSheafify_naturality]
  rw [Category.assoc, sheafificationAdjunction_counit_app_val, toSheafify_sheafifyLift,
    Category.comp_id]

variable (f : Y ⟶ X) (hf : IsLocalHomeomorph f)

set_option hygiene false in
local notation "P" => post f hf
set_option hygiene false in
local notation "P*" => (P).sheafPushforwardContinuous Mod T(Y) T(X)

local instance constantPost_isLeftAdjoint : (P).IsLeftAdjoint := (postPullbackAdjunction f hf).isLeftAdjoint

/-- Restricting constant coefficients by postcomposition preserves their
locally constant section description. -/
theorem constantSheafLocallyConstantIso_post (M : Mod) :
    ((directImageConstantIso (J := T(Y)) (S := T(X)) (P) R).hom.app M) ≫ (e(Y)).hom.app M =
      (P*).map ((e(X)).hom.app M) := by
  let a := (directImageConstantIso (J := T(Y)) (S := T(X)) (P) R).app M
  suffices h : a.inv ≫ (P*).map ((e(X)).hom.app M) = (e(Y)).hom.app M by
    change a.hom ≫ (e(Y)).hom.app M = _
    rw [← h, Iso.hom_inv_id_assoc]
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext T(Y) _ _ ((L(Y)).obj M).property
  have ha : toSheafify T(Y) ((Functor.const Y.LocalHomeomorphOverᵒᵖ).obj M) ≫ a.inv.hom =
      Functor.whiskerLeft (P).op (toSheafify T(X) ((Functor.const X.LocalHomeomorphOverᵒᵖ).obj M)) := by
    rw [← directImageConstantIso_hom_toSheafify (J := T(Y)) (S := T(X)) (P) R M,
      Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom]
    change Functor.whiskerLeft (P).op _ ≫ (a.hom ≫ a.inv).hom = _
    rw [Iso.hom_inv_id]
    exact Category.comp_id _
  symm
  change toSheafify T(Y) _ ≫ ((e(Y)).hom.app M).hom =
    toSheafify T(Y) _ ≫ a.inv.hom ≫ ((P*).map ((e(X)).hom.app M)).hom
  rw [constantSheafLocallyConstantIso_toSheafify, ← Category.assoc, ha]
  change constToLocallyConstant Y R M = Functor.whiskerLeft (P).op
    (toSheafify T(X) ((Functor.const X.LocalHomeomorphOverᵒᵖ).obj M) ≫ ((e(X)).hom.app M).hom)
  rw [constantSheafLocallyConstantIso_toSheafify]
  rfl

end TopCat.LocalHomeomorphOver
