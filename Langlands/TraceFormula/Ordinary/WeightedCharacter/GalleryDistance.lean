import Langlands.LinearAlgebra.GMFamilies
import Langlands.Representation.Plancherel.DynamicCommonLeviGallery

/-! # From chamber signs to distance additivity for dynamic parabolics -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GMFamily
open Langlands.Plancherel.DynamicCommonLeviComposition

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- For each relative root, its strict signs on the cocharacters are
recorded by membership of two vectors in the corresponding chambers. -/
def GallerySigns {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {A : CommGroupScheme (Spec (CommRingCat.of F))} (i : A.toGrp ⟶ G)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (ν : Finset E → cocharacterLattice A) : Prop :=
  ∀ α ∈ relativeRoots i, ∃ β : E, ∃ δ₀ : E, ∀ P ∈ parabolics R a,
    (0 < latticePairing A α (ν P) ↔ β ∈ P) ∧ (latticePairing A α (ν P) < 0 ↔ δ₀ ∈ P)

/-- For any base chamber and adjacent targets, one of the two orders is
additive for both the radical and the opposite radical. -/
def GalleryDistanceStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (i : A.toGrp ⟶ G), IsSplitTorus A.toGrp →
    ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) (a : Submodule ℝ E) (ν : Finset E → cocharacterLattice A),
    GallerySigns i R a ν →
    let ψ := fun S => CommGroupScheme.groupHom (ν S) ≫ i
    ∀ P ∈ parabolics R a, ∀ Q ∈ parabolics R a, ∀ S ∈ parabolics R a,
      ((∀ r ∈ P, r ∈ S → r ∈ Q) → IsDistanceAdditive (ψ P) (ψ Q) (ψ S)) ∧
      ∀ v : a, IsAdjacentAlong R a Q S v →
        IsDistanceAdditive (ψ P) (ψ Q) (ψ S) ∨ IsDistanceAdditive (ψ P) (ψ S) (ψ Q)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
