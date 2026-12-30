import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryRealization
import Langlands.Representation.Plancherel.DynamicRepresentedGalleryOperators

/-! # Dynamic vertices and outer cocharacters indexed by Euclidean chambers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.GMFamily
open Langlands.Plancherel.DynamicOppositeStandardIntertwining
open Langlands.Plancherel.DynamicCommonLeviComposition
open Langlands.Plancherel.DynamicCommonLeviPresentations
attribute [local instance] dynamicOppositeStandardIntertwiningIsAffine

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- Each chamber gives a vertex with the specified literal Levi. Adjacent
targets give an additive order from any base and a wall with the actual
cocharacter recording precisely the normal line. -/
def GalleryVerticesStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (_hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {j : A.toGrp ⟶ parameterScheme χ}
    (hj : IsSplitComponent j)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (e : V A ≃ₗ[ℝ] a),
    let i := j ≫ Dynamic.Affine.centralizerHom χ
    IsRootSet R → (R.image (restrictedRoot a)).erase 0 = actualRootVectors i hj.1.1.1 e →
    ∃ J : Finset E → GalleryVertex χ,
      (∀ P ∈ parabolics R a, ∃ ν₀, RealizesChamber i R a e P ν₀ ∧
        (J P).val = CommGroupScheme.groupHom ν₀ ≫ i) ∧
      ∀ Q ∈ parabolics R a, ∀ S ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a Q S v →
        (∀ P ∈ parabolics R a,
          IsDistanceAdditive (J P).val (J Q).val (J S).val ∨
          IsDistanceAdditive (J P).val (J S).val (J Q).val) ∧
        ∃ (W : DynamicRankOneWall χ (J Q).val (J S).val) (τ : cocharacterLattice A),
          W.outer = CommGroupScheme.groupHom τ ≫ i ∧
          ∀ α ∈ relativeRoots i, latticePairing A α τ = 0 ↔ ∃ t : ℝ, rootVectorIn e α = t • v

end Langlands.TraceFormula.Ordinary.WeightedCharacter
