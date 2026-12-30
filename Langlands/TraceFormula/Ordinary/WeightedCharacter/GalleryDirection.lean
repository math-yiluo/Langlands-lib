import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryRealization

/-! # A rational wall with the prescribed Euclidean normal -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.GMFamily
open Langlands.GroupScheme.RationalCocharacter Langlands.LinearAlgebra.RationalSpan

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- Adjacent chambers define a rational wall direction whose vanishing
roots have vectors in precisely the given normal line. -/
def GalleryDirectionStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (i : A.toGrp ⟶ G)
    (hA : IsSplitTorus A.toGrp)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (e : V A ≃ₗ[ℝ] a),
    (R.image (restrictedRoot a)).erase 0 = actualRootVectors i hA e →
    ∀ (P Q : Finset E) (v : a) (ν₀ ν : cocharacterLattice A),
    RealizesChamber i R a e P ν₀ → RealizesChamber i R a e Q ν →
    IsGenericCocharacter i ν₀ → IsGenericCocharacter i ν → IsAdjacentAlong R a P Q v →
    ∃ w : Space A,
      IsWallDirection i (rationalCocharacterEvaluation ν₀) (rationalCocharacterEvaluation ν) w ∧
      ∀ α ∈ relativeRoots i, w (toRat α) = 0 ↔ ∃ t : ℝ, rootVectorIn e α = t • v

end Langlands.TraceFormula.Ordinary.WeightedCharacter
