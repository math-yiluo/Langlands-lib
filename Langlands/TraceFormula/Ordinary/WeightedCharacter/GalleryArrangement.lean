import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryKernel
import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryVertices
import Langlands.Representation.Plancherel.DynamicOppositeCanonicalScalar

/-! # A common parameter map for the dynamic gallery of a split component -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.GMFamily
open Langlands.Plancherel Langlands.Plancherel.DynamicOppositeStandardIntertwining
open Langlands.Plancherel.DynamicCommonLeviComposition
open Langlands.Plancherel.DynamicCommonLeviPresentations
attribute [local instance] dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- An assignment of vertices and parameters with the additive distance and
valuation kernel conditions at every adjacent pair. -/
def GalleryArrangement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (J : Finset E → GalleryVertex χ)
    (L : StrongDual ℝ a ≃L[ℝ] GalleryParameter (parameterScheme χ)) : Prop :=
  ∀ Q ∈ parabolics R a, ∀ S ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a Q S v →
    (∀ P ∈ parabolics R a,
      IsDistanceAdditive (J P).val (J Q).val (J S).val ∨
      IsDistanceAdditive (J P).val (J S).val (J Q).val) ∧
    ∃ W : DynamicRankOneWall χ (J Q).val (J S).val,
      ∀ p q : StrongDual ℝ a, p v = q v →
      ∀ k : Additive (rationalDiscreteValuationImage (parameterScheme χ)),
        rationalValuationImageMap (W.wall.l ≫ W.wall.q) k.toMul = 1 →
        galleryCoordinate (parameterScheme χ) (parameterScheme_isConnectedReductive χ hG) k (L p) =
          galleryCoordinate (parameterScheme χ) (parameterScheme_isConnectedReductive χ hG) k (L q)

/-- The common parameter map can be chosen with the uniformizer normalization
and the vertices with the actual chamber signs. -/
def GalleryArrangementStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {j : A.toGrp ⟶ parameterScheme χ}
    (hj : IsSplitComponent j)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (e : V A ≃ₗ[ℝ] a),
    let i := j ≫ Dynamic.Affine.centralizerHom χ
    GalleryMetric i e → IsRootSet R →
    (R.image (restrictedRoot a)).erase 0 = actualRootVectors i hj.1.1.1 e →
    ∃ (J : Finset E → GalleryVertex χ) (L : StrongDual ℝ a ≃L[ℝ] GalleryParameter (parameterScheme χ)),
      (∀ P ∈ parabolics R a, ∃ ν₀, RealizesChamber i R a e P ν₀ ∧
        (J P).val = CommGroupScheme.groupHom ν₀ ≫ i) ∧
      (∀ p z, galleryCoordinate (parameterScheme χ) (parameterScheme_isConnectedReductive χ hG)
        (galleryLattice j z) (L p) = p (e (1 ⊗ₜ[ℤ] z))) ∧
      GalleryArrangement hG χ R a J L

end Langlands.TraceFormula.Ordinary.WeightedCharacter
