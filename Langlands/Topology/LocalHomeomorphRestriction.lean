/-
The proof of `lanEvaluationIso` adapts `lanEvaluationIsoColim` in
`Mathlib/CategoryTheory/Functor/Flat.lean` of Mathlib
(https://github.com/leanprover-community/mathlib4), commit
56a005855ea17e0b0958f73ec801ae140b0a1679. The upstream header reads:

  Copyright (c) 2021 Andrew Yang. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Andrew Yang

The Apache License, Version 2.0, is retained at `licenses/Mathlib/LICENSE`.
Modified in Langlands-lib, 3 December 2026: specialize the Kan extension
evaluation proof to postcomposition on local-homeomorphism sites and the
universes of these sites and their module coefficients.
-/
import Langlands.Topology.LocalHomeomorphOpens
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Topology.Sheaves.Abelian

/-! # Restriction and extension along a local homeomorphism -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace TopCat.LocalHomeomorphOver

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {T S : TopCat.{u}} (f : S ⟶ T) (hf : IsLocalHomeomorph f)

/-- Composition of local homeomorphisms with the structure morphism `f`. -/
abbrev post : S.LocalHomeomorphOver ⥤ T.LocalHomeomorphOver :=
  MorphismProperty.Over.map ⊤ (show TopCat.isLocalHomeomorph f from hf)

private instance : PreservesLimitsOfShape WalkingCospan (post f hf) := by
  let G (U : TopCat.{u}) := MorphismProperty.Over.forget TopCat.isLocalHomeomorph ⊤ U ⋙ Over.forget U
  have : PreservesLimitsOfShape WalkingCospan (post f hf ⋙ G T) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (G S))
  have : ReflectsLimitsOfShape WalkingCospan (G T) := reflectsLimitsOfShape_of_reflectsIsomorphisms
  exact preservesLimitsOfShape_of_reflects_of_preserves (post f hf) (G T)

instance post_isContinuous : (post f hf).IsContinuous (topology S) (topology T) := by
  change (post f hf).IsContinuous (precoverage S).toGrothendieck (precoverage T).toGrothendieck
  apply Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy
  intro U R hR
  change R ∈ ((Types.jointlySurjectivePrecoverage.comap (points T)).comap (post f hf)) U
  rw [← Precoverage.comap_comp, Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
  exact (Presieve.mem_comap_jointlySurjectivePrecoverage_iff (points S)).mp hR

instance post_isCocontinuous : (post f hf).IsCocontinuous (topology S) (topology T) where
  cover_lift {U} R hR := by
    rw [mem_topology_iff] at hR ⊢
    intro x
    obtain ⟨V, a, ha, y, hy⟩ := hR x
    let V' : S.LocalHomeomorphOver := MorphismProperty.Over.mk ⊤ (a.left ≫ U.hom)
      (TopCat.isLocalHomeomorph.comp_mem a.left U.hom (isLocalHomeomorph_left a) U.prop)
    let b : V' ⟶ U := MorphismProperty.Over.homMk a.left rfl
    let e : (post f hf).obj V' ⟶ V := MorphismProperty.Over.homMk (𝟙 V.left) (by
      change 𝟙 _ ≫ V.hom = (a.left ≫ U.hom) ≫ f
      rw [Category.id_comp, Category.assoc]
      exact (MorphismProperty.Over.w a).symm)
    refine ⟨V', b, ?_, y, hy⟩
    have he : (post f hf).map b = e ≫ a := by
      apply MorphismProperty.Over.Hom.ext
      exact (Category.id_comp a.left).symm
    change R ((post f hf).map b)
    rw [he]
    exact R.downward_closed ha e

/-- Base change of local homeomorphisms along `f`. -/
abbrev pullbackSiteMap : T.LocalHomeomorphOver ⥤ S.LocalHomeomorphOver :=
  MorphismProperty.Over.pullback TopCat.isLocalHomeomorph ⊤ f

/-- Composition of local homeomorphisms is left adjoint to their base change. -/
def postPullbackAdjunction : post f hf ⊣ pullbackSiteMap f :=
  MorphismProperty.Over.mapPullbackAdj TopCat.isLocalHomeomorph ⊤ f hf (by trivial)

include hf in
theorem pullbackSiteMap_isContinuous : (pullbackSiteMap f).IsContinuous (topology T) (topology S) :=
  (postPullbackAdjunction f hf).isContinuous_of_isCocontinuous (topology S) (topology T)

private abbrev Lift (U : T.LocalHomeomorphOver) := {s : U.left ⟶ S // s ≫ f = U.hom}

private def liftObject (U : T.LocalHomeomorphOver) (s : Lift f U) : S.LocalHomeomorphOver :=
  have hs : TopCat.isLocalHomeomorph (s.val ≫ f) := by rw [s.property]; exact U.prop
  MorphismProperty.Over.mk ⊤ s.val
    (TopCat.isLocalHomeomorph.of_postcomp (W' := TopCat.isLocalHomeomorph) s.val f hf hs)

private def liftArrow (U : T.LocalHomeomorphOver) (s : Lift f U) :
    U ⟶ (post f hf).obj (liftObject f hf U s) :=
  MorphismProperty.Over.homMk (𝟙 U.left) (by simpa [liftObject] using s.property)

private def liftArrows (U : T.LocalHomeomorphOver) :
    Discrete (Lift f U) ⥤ CostructuredArrow (post f hf).op (op U) :=
  Discrete.functor fun s => CostructuredArrow.mk (liftArrow f hf U s).op

private def arrowLift (U : T.LocalHomeomorphOver) (d : CostructuredArrow (post f hf).op (op U)) :
    Lift f U :=
  ⟨d.hom.unop.left ≫ d.left.unop.hom, by
    rw [Category.assoc]
    exact MorphismProperty.Over.w d.hom.unop⟩

private def toLift (U : T.LocalHomeomorphOver) (d : CostructuredArrow (post f hf).op (op U)) :
    StructuredArrow d (liftArrows f hf U) :=
  StructuredArrow.mk (Y := Discrete.mk (arrowLift f hf U d))
    (CostructuredArrow.homMk
      (MorphismProperty.Over.homMk (A := liftObject f hf U (arrowLift f hf U d))
        (B := d.left.unop) d.hom.unop.left rfl).op (by
        apply Quiver.Hom.unop_inj
        apply MorphismProperty.Over.Hom.ext
        exact Category.id_comp _))

private theorem factor_left (U : T.LocalHomeomorphOver)
    (d : CostructuredArrow (post f hf).op (op U)) (s : StructuredArrow d (liftArrows f hf U)) :
    s.hom.left.unop.left = d.hom.unop.left := by
  have h := congrArg (fun a => a.unop.left) s.hom.w
  change 𝟙 U.left ≫ s.hom.left.unop.left = d.hom.unop.left at h
  simpa using h

private theorem lift_eq_of_hom (U : T.LocalHomeomorphOver)
    (d : CostructuredArrow (post f hf).op (op U)) (s : StructuredArrow d (liftArrows f hf U)) :
    s.right.as = arrowLift f hf U d := by
  apply Subtype.ext
  have h := MorphismProperty.Over.w s.hom.left.unop
  change s.hom.left.unop.left ≫ d.left.unop.hom = s.right.as.val at h
  rw [factor_left f hf U d s] at h
  exact h.symm

private theorem liftArrows_map_left (U : T.LocalHomeomorphOver) {s t : Discrete (Lift f U)}
    (h : s ⟶ t) : ((liftArrows f hf U).map h).left.unop.left = 𝟙 U.left := by
  have hst : s = t := Discrete.ext (Discrete.eq_of_hom h)
  subst t
  have hh : h = 𝟙 s := Subsingleton.elim _ _
  subst h
  rw [CategoryTheory.Functor.map_id]
  rfl

private instance liftArrows_final (U : T.LocalHomeomorphOver) : (liftArrows f hf U).Final where
  out d := by
    have : Nonempty (StructuredArrow d (liftArrows f hf U)) := ⟨toLift f hf U d⟩
    apply zigzag_isConnected
    intro s t
    apply Zigzag.of_hom
    have hst : s.right = t.right := Discrete.ext ((lift_eq_of_hom f hf U d s).trans
      (lift_eq_of_hom f hf U d t).symm)
    refine StructuredArrow.homMk (eqToHom hst) ?_
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    change ((liftArrows f hf U).map _).left.unop.left ≫ s.hom.left.unop.left =
      t.hom.left.unop.left
    rw [liftArrows_map_left]
    erw [Category.id_comp]
    rw [factor_left, factor_left]

variable (R : Type u) [CommRing R]

private instance (U : T.LocalHomeomorphOverᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (post f hf).op U) (ModuleCat.{u} R) :=
  Functor.Final.hasColimitsOfShape_of_final (liftArrows f hf U.unop)

private instance (U : T.LocalHomeomorphOverᵒᵖ) :
    HasExactColimitsOfShape (CostructuredArrow (post f hf).op U) (ModuleCat.{u} R) :=
  hasExactColimitsOfShape_of_final (ModuleCat.{u} R) (liftArrows f hf U.unop)

private instance (G : S.LocalHomeomorphOverᵒᵖ ⥤ ModuleCat.{u} R) :
    (post f hf).op.HasPointwiseLeftKanExtension G := fun _ => inferInstance

private def lanEvaluationIso (U : T.LocalHomeomorphOverᵒᵖ) :
    (post f hf).op.lan ⋙ (evaluation T.LocalHomeomorphOverᵒᵖ (ModuleCat.{u} R)).obj U ≅
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj
        (CostructuredArrow.proj (post f hf).op U) ⋙ colim :=
  NatIso.ofComponents (fun G =>
    IsColimit.coconePointUniqueUpToIso
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (post f hf).op G U)
      (colimit.isColimit _)) (fun {G₁ G₂} φ => by
    apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (post f hf).op G₁ U).hom_ext
    intro d
    have h₁ := fun (G : S.LocalHomeomorphOverᵒᵖ ⥤ ModuleCat.{u} R) =>
      IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (post f hf).op G U)
        (colimit.isColimit _) d
    have h₂ := congr_app ((post f hf).op.lanUnit.naturality φ) d.left
    dsimp at h₁ h₂ ⊢
    simp only [Category.assoc] at h₁ ⊢
    simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
    rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
      ι_colimMap, Functor.whiskerLeft_app]
    rfl)

private instance : PreservesFiniteLimits ((post f hf).op.lan :
    (S.LocalHomeomorphOverᵒᵖ ⥤ ModuleCat.{u} R) ⥤ T.LocalHomeomorphOverᵒᵖ ⥤ ModuleCat.{u} R) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{u}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation _ J
  intro U
  exact preservesLimitsOfShape_of_natIso (lanEvaluationIso f hf R U).symm

private instance hasSheafifyLocalHomeomorphOver (U : TopCat.{u}) :
    HasSheafify (topology U) (ModuleCat.{u} R) :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (Opens.grothendieckTopology U) (topology U)
    (opensInclusion U)

/-- Restrict sheaves on local homeomorphisms along composition with `f`. -/
def siteRestriction : CategoryTheory.Sheaf (topology T) (ModuleCat.{u} R) ⥤
    CategoryTheory.Sheaf (topology S) (ModuleCat.{u} R) :=
  (post f hf).sheafPushforwardContinuous (ModuleCat.{u} R) (topology S) (topology T)

/-- Restriction on ordinary module sheaves along a local homeomorphism. -/
def restriction : TopCat.Sheaf (ModuleCat.{u} R) T ⥤ TopCat.Sheaf (ModuleCat.{u} R) S :=
  (opensSheafEquiv T (ModuleCat.{u} R)).functor ⋙ siteRestriction f hf R ⋙
    (opensSheafEquiv S (ModuleCat.{u} R)).inverse

/-- Ordinary direct image, computed by base change of local homeomorphisms. -/
def pushforward : TopCat.Sheaf (ModuleCat.{u} R) S ⥤ TopCat.Sheaf (ModuleCat.{u} R) T := by
  have := pullbackSiteMap_isContinuous f hf
  exact ((opensSheafEquiv S (ModuleCat.{u} R)).functor ⋙
    (pullbackSiteMap f).sheafPushforwardContinuous (ModuleCat.{u} R) (topology T) (topology S)) ⋙
      (opensSheafEquiv T (ModuleCat.{u} R)).inverse

/-- Ordinary restriction is left adjoint to ordinary direct image. -/
def restrictionPushforwardAdjunction : restriction f hf R ⊣ pushforward f hf R := by
  have := pullbackSiteMap_isContinuous f hf
  exact ((opensSheafEquiv T (ModuleCat.{u} R)).toAdjunction.comp
    (((postPullbackAdjunction f hf).sheafPushforwardContinuous (E := ModuleCat.{u} R)
      (topology S) (topology T)).comp
        (opensSheafEquiv S (ModuleCat.{u} R)).symm.toAdjunction))

/-- Extension along a local homeomorphism by sheafifying the left Kan extension. -/
def extension : CategoryTheory.Sheaf (topology S) (ModuleCat.{u} R) ⥤
    CategoryTheory.Sheaf (topology T) (ModuleCat.{u} R) :=
  Functor.sheafPullbackConstruction.sheafPullback (post f hf) (ModuleCat.{u} R)
    (topology S) (topology T)

/-- Extension is left adjoint to restriction. -/
def extensionAdjunction : extension f hf R ⊣ siteRestriction f hf R :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (post f hf) (ModuleCat.{u} R) (topology S) (topology T)

instance : PreservesFiniteLimits (extension f hf R) := by
  dsimp only [extension, Functor.sheafPullbackConstruction.sheafPullback]
  infer_instance

instance : PreservesLimits (siteRestriction f hf R) :=
  (extensionAdjunction f hf R).rightAdjoint_preservesLimits

instance : PreservesColimits (siteRestriction f hf R) := by
  have := pullbackSiteMap_isContinuous f hf
  exact ((postPullbackAdjunction f hf).sheafPushforwardContinuous (E := ModuleCat.{u} R)
    (topology S) (topology T)).leftAdjoint_preservesColimits

instance : PreservesFiniteLimits (restriction f hf R) := by
  dsimp only [restriction]
  infer_instance

instance : PreservesFiniteColimits (restriction f hf R) := by
  dsimp only [restriction]
  infer_instance

instance : (restriction f hf R).Additive :=
  Functor.additive_of_preserves_binary_products (restriction f hf R)

instance : (siteRestriction f hf R).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (extensionAdjunction f hf R)

instance : (restriction f hf R).PreservesInjectiveObjects := by
  dsimp only [restriction]
  infer_instance

end TopCat.LocalHomeomorphOver
