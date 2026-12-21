import Langlands.TraceFormula.GeometricKernel.Adelic
import Langlands.Global.AdelicLocalFinitenessStatement
import Langlands.Global.AdelicConstantTermDirectionalGrowth

/-! # Growth of right derivatives of restricted twisted rational sums -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints InfiniteAdelicGroupPoints Geometry.Manifold

/-- Common right level and first-variable growth exponent for all right
orbital derivatives in the second variable, uniformly in the restriction. -/
def KernelGrowthStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (d : ℕ) (hs : SmoothOfRelativeDimension d G.X.hom)
    (N : ℕ) (ρ : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup ρ →
    ∀ (θ : G ≅ G) (f : AdelicGroupPoints F G → ℂ), IsAdelicTestFunction F G f →
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    let A := AdelicGroupPoints F G
    let Φ := fun (s : Set A) (x y : A) => rationalSum (rationalSubgroup F G)
      (adelicPointsIso F θ).toMulEquiv 1 (average hG f) s x y 1
    ∃ (L : Subgroup (FiniteAdelicGroupPoints F G)) (e : ℕ),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
      (∀ s x, Continuous (Φ s x) ∧
        (∀ b : FiniteAdelicGroupPoints F G, ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞
          (fun y : InfiniteAdelicGroupPoints F G => Φ s x (pair F G y b))) ∧
        ∀ l ∈ L, ∀ y, Φ s x (y * ofFinite F G l) = Φ s x y) ∧
      ∀ w : List (smoothModel F d), ∃ B : ℝ, 0 ≤ B ∧ ∀ s x y,
        ‖adelicIteratedDirectionalValue hs w (Φ s x) y‖ ≤
          B * RepresentationGrowth.adelicHeight F G ρ x ^ e

end Langlands.TraceFormula.GeometricKernel.Adelic
