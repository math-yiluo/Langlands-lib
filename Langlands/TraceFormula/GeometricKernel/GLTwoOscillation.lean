import Langlands.TraceFormula.GeometricKernel.GLTwoTwist
import Langlands.TraceFormula.GeometricKernel.Central
import Langlands.TraceFormula.CompactSmoothAdelicGLTest

/-! # Variation under radical translation on the split GL₂ cusp -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- A compact set of radical representatives adapted to the finite level
and the uniform first-order estimate for right translation of the central average. -/
def OscillationStatement : Prop :=
  CentralAverageStatement →
  let N := AdelicSubgroupPoints.adelicPoints ℚ group radical
  let Λ := AdelicSubgroupPoints.rationalSubgroup ℚ group radical
  ∀ φ : CompactSmoothAdelicGLTest ℚ 2,
    let f := φ.val ∘ GeneralLinearGroupPoints.adelicHomeomorph ℚ 2
    Continuous f ∧ HasCompactSupport f ∧
    ∀ C : Set Points, IsCompact C →
      ∃ (R : Set N) (D : Set Points) (L : ℝ), IsCompact R ∧ IsCompact D ∧ C ⊆ D ∧ 0 ≤ L ∧
        (∀ q : LeftCosetSpace Λ, ∃ n ∈ R, LeftCosetSpace.mk Λ n = q) ∧
        ∀ u ≥ (0 : ℝ), ∀ y : Points, InSiegel C u y → ∀ n ∈ R,
          InSiegel D u (n.val * y) ∧ ∀ g : Points,
            ‖average f (g * (y⁻¹ * n.val * y)) - average f g‖ ≤ L * Real.exp (-u)

end Langlands.TraceFormula.GeometricKernel.GLTwo
