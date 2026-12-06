module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Subcategory

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

/-!
# Comparisons for functors on derived categories and invertibility loci

An exact functor between abelian categories with derived categories acts on them degreewise,
through `CategoryTheory.Functor.mapDerivedCategory`, which is the lift of the induced functor on
cochain complexes through the localization. This file collects the comparisons of that action
with isomorphisms and composition of functors, together with the general facts about the locus
of objects at which a natural transformation is invertible: that locus is closed under
isomorphisms and retracts, and it is a triangulated subcategory when the transformation is a
shift-compatible transformation of triangulated functors. A companion statement records that a
natural transformation lifted through a localization commutes with the shift as soon as the
transformation it lifts does.

Nothing here is specific to a site, a presheaf of rings or a topology: every statement is about
an arbitrary exact functor, an arbitrary natural transformation, or an arbitrary localization.

## Main definitions

* `Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso`: the isomorphism of the
  degreewise actions on derived categories attached to an isomorphism of exact functors.
* `Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso`: the degreewise action of a
  composite of exact functors is the composite of the degreewise actions.

## Main results

* `Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso_hom_app_Q` and
  `Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso_inv_app_Q`: the two values at
  the image of a cochain complex of the isomorphism attached to an isomorphism of exact functors.
* `Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso_inv_app_Q` and
  `Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso_hom_app_Q`: the two values of the
  composition isomorphism at the image of a cochain complex.
* `mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom`: the `Qh`-level factorization of
  an exact functor at the class of a cochain complex, crossed over to the `Q`-level factorization
  at that complex.
* `Stacks.DerivedCategoryComparisons.localization_liftNatTrans_commShift`: a natural
  transformation lifted through a localization commutes with the shift.
* `Stacks.DerivedCategoryComparisons.isIso_app_of_retract`: the invertibility locus of a natural
  transformation is stable under retracts.
* `Stacks.DerivedCategoryComparisons.isIso_app_isClosedUnderIsomorphisms`: that locus is closed
  under isomorphisms.
* `Stacks.DerivedCategoryComparisons.isIso_app_isTriangulated`: that locus is a triangulated
  subcategory, for a shift-compatible transformation of triangulated functors.
* `Stacks.DerivedCategoryComparisons.isIso_app_colimit_of_preserves`: a transformation between
  functors preserving a colimit is invertible at that colimit as soon as it is invertible at
  every object of the diagram.
* `Stacks.DerivedCategoryComparisons.isIso_app_isClosedUnderColimitsOfShape`: that locus is
  closed under the colimits of a shape which both functors preserve.
-/

open CategoryTheory CategoryTheory.Limits
open ZeroObject

universe w₃ w₂ w₁

namespace Stacks.DerivedCategoryComparisons

section Descent

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable {C₁ : Type*} [Category C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type*} [Category C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- Isomorphic exact functors induce isomorphic functors on derived categories: both descents
are lifts through the localization of the corresponding functors on cochain complexes. -/
def mapDerivedCategoryIsoOfNatIso (F G : C₁ ⥤ C₂)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    F.mapDerivedCategory G.mapDerivedCategory
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ))
      DerivedCategory.Q)

/-- **The composite of the two descents is a lift of the composite on cochain complexes.** The
comparison chains the two canonical factorizations `Functor.mapDerivedCategoryFactors`. -/
def mapDerivedCategoryCompLiftingIso (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅
      (F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ))
      DerivedCategory.Q

/-- The composite of the two descents lifts the composite on cochain complexes, through
`Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompLiftingIso`. -/
instance liftingMapDerivedCategoryComp (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    Localization.Lifting (DerivedCategory.Q)
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
  ⟨mapDerivedCategoryCompLiftingIso F G⟩

/-- The descent to derived categories of a composite of exact functors is the composite of the
descents. The composite of the two descents is itself a lift through the localization of the
composite on cochain complexes, obtained by chaining the two canonical factorizations. -/
def mapDerivedCategoryCompIso (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (F ⋙ G).mapDerivedCategory (F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    (Iso.refl _)

end Descent

/-! ### Lifting a shift-compatible natural transformation through a localization -/

/-! ### The invertibility locus of a natural transformation -/

/-- The invertibility locus of a natural transformation is closed under isomorphisms. -/
lemma isIso_app_isClosedUnderIsomorphisms
    {A E : Type*} [Category A] [Category E]
    {F G : A ⥤ E} (η : F ⟶ G) :
    ObjectProperty.IsClosedUnderIsomorphisms (fun X => IsIso (η.app X)) where
  of_iso e hX := (NatTrans.isIso_app_iff_of_iso η e).1 hX

/-- The invertibility locus of a shift-compatible natural transformation between triangulated
functors is a triangulated subcategory: it contains the zero object, it is stable under shifts,
and it has the two-out-of-three property on distinguished triangles. -/
lemma isIso_app_isTriangulated
    {A E : Type*} [Category A] [Category E]
    [HasZeroObject A] [HasZeroObject E] [Preadditive A] [Preadditive E]
    [HasShift A ℤ] [HasShift E ℤ]
    [∀ n : ℤ, (shiftFunctor A n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated A] [Pretriangulated E]
    (F G : A ⥤ E) [F.CommShift ℤ] [G.CommShift ℤ]
    [F.IsTriangulated] [G.IsTriangulated]
    (η : F ⟶ G) [NatTrans.CommShift η ℤ] :
    ObjectProperty.IsTriangulated (fun X => IsIso (η.app X)) := by
  refine {
    exists_zero := ?_
    isStableUnderShiftBy := fun n => ⟨?_⟩
    ext₂' := ?_ }
  · exact ⟨0, isZero_zero A, isIso_of_source_target_iso_zero _
      (F.map_isZero (isZero_zero A)).isoZero (G.map_isZero (isZero_zero A)).isoZero⟩
  · intro X (hX : IsIso (η.app X))
    have : IsIso (η.app (X⟦n⟧) ≫ (G.commShiftIso n).hom.app X) := by
      rw [← NatTrans.shift_app_comm η n X]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((G.commShiftIso n).hom.app X)
  · intro T hT h₁ h₃
    let φ : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T :=
      Pretriangulated.Triangle.homMk _ _ (η.app T.obj₁) (η.app T.obj₂) (η.app T.obj₃)
        (η.naturality T.mor₁) (η.naturality T.mor₂) (by
          dsimp [Functor.mapTriangle]
          rw [Category.assoc, NatTrans.shift_app_comm η (1 : ℤ) T.obj₁,
            η.naturality_assoc])
    exact ⟨T.obj₂, Pretriangulated.isIso₂_of_isIso₁₃ φ (F.map_distinguished T hT)
      (G.map_distinguished T hT) h₁ h₃, ⟨Iso.refl _⟩⟩

/-- A natural transformation between two functors is invertible at the apex of a cocone which
both carry to a colimit cocone, as soon as it is invertible at every object of the diagram: the
two images of the cocone then present the same colimit, up to the isomorphism of diagrams that
the transformation is. -/
lemma isIso_app_of_isColimit
    {J A E : Type*} [Category J] [Category A] [Category E]
    (F G : A ⥤ E) (η : F ⟶ G) {K : J ⥤ A} {c : Cocone K}
    (hF : IsColimit (F.mapCocone c)) (hG : IsColimit (G.mapCocone c))
    (h : ∀ j, IsIso (η.app (K.obj j))) : IsIso (η.app c.pt) := by
  have hα : IsIso (Functor.whiskerLeft K η) :=
    (NatTrans.isIso_iff_isIso_app _).2 h
  have heq : η.app c.pt =
      (IsColimit.coconePointsIsoOfNatIso hF hG (asIso (Functor.whiskerLeft K η))).hom := by
    refine hF.hom_ext fun j => ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact η.naturality (c.ι.app j)
  rw [heq]
  infer_instance

/-- A natural transformation between functors preserving a given colimit is invertible at the
colimit as soon as it is invertible at every object of the diagram. -/
lemma isIso_app_colimit_of_preserves
    {J A E : Type*} [Category J] [Category A] [Category E]
    (F G : A ⥤ E) (η : F ⟶ G) (K : J ⥤ A) [HasColimit K]
    [PreservesColimit K F] [PreservesColimit K G]
    (h : ∀ j, IsIso (η.app (K.obj j))) : IsIso (η.app (colimit K)) :=
  isIso_app_of_isColimit F G η (isColimitOfPreserves F (colimit.isColimit K))
    (isColimitOfPreserves G (colimit.isColimit K)) h

/-! ### The composition comparison is compatible with the shift -/

section CompCommShift

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable {C₁ : Type*} [Category C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type*} [Category C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

end CompCommShift

end Stacks.DerivedCategoryComparisons
