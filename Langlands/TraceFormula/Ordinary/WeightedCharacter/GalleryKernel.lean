import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryCoordinates
import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryMetric
import Langlands.Representation.Plancherel.RationalRestrictionSurjectivity

/-! # Wall agreement on the actual valuation kernel -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Plancherel
open Langlands.GMFamily

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- Two parameters agreeing on the normal to the wall agree on the kernel
of the map of valuation images to the intermediate group. -/
def GalleryKernelStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (hM : IsConnectedReductive M), IsConnectedReductive H →
    ∀ {A : CommGroupScheme (Spec (CommRingCat.of F))} (j : A.toGrp ⟶ M), IsSplitComponent j →
    ∀ (g : M ⟶ H) {B : Type v} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
      [FiniteDimensional ℝ B] (e : V A ≃ₗ[ℝ] B) (v : B), GalleryMetric (j ≫ g) e →
    (∀ α ∈ relativeRoots (j ≫ g), ∃ t : ℝ, rootVectorIn e α = t • v) →
    ∀ L : StrongDual ℝ B ≃L[ℝ] GalleryParameter M,
    (∀ p z, galleryCoordinate M hM (galleryLattice j z) (L p) = p (e (1 ⊗ₜ[ℤ] z))) →
    ∀ p q : StrongDual ℝ B, p v = q v → ∀ k : Additive (rationalDiscreteValuationImage M),
      rationalValuationImageMap g k.toMul = 1 →
      galleryCoordinate M hM k (L p) = galleryCoordinate M hM k (L q)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
