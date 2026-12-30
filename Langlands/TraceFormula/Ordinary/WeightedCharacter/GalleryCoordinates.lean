import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryParameters
import Langlands.Representation.Plancherel.RenardUniformizerSection
import Langlands.Global.GMFamilyFieldDescent

/-! # Real dual parameters in the valuation coordinates of a split component -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- The actual valuation class of a split torus cocharacter evaluated at
an order-one uniformizer and then mapped into the group. -/
def galleryLattice {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (j : A.toGrp ⟶ H) :
    cocharacterLattice A →+ Additive (rationalDiscreteValuationImage H) :=
  ((rationalValuationImageProjection H).comp
    ((rationalPoints.map j).comp (RenardCartan.uniformizerSection A))).toAdditive

/-- Every real dual parameter is represented uniquely in the actual valuation
coordinates, with the order-one normalization on the split component. -/
def GalleryCoordinatesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] (hH : IsConnectedReductive H)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (j : A.toGrp ⟶ H), IsSplitComponent j →
    ∀ {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      (e : V A ≃ₗ[ℝ] B),
    Function.Injective (galleryLattice j) ∧
    (∃ n : ℕ, 0 < n ∧ ∀ k, ∃ z, galleryLattice j z = n • k) ∧
    ∃! L : StrongDual ℝ B ≃L[ℝ] GalleryParameter H,
      ∀ p z, galleryCoordinate H hH (galleryLattice j z) (L p) = p (e (1 ⊗ₜ[ℤ] z))

end Langlands.TraceFormula.Ordinary.WeightedCharacter
