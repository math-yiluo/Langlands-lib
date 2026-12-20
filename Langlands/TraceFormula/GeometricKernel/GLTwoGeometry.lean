import Langlands.TraceFormula.GeometricKernel.GLTwoTwist
import Langlands.TraceFormula.GeometricKernel.GLTwoCutoff

/-! # Reduction, separation and counting in the split rank-one cusp -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- Siegel covering, separation of nonidentity Borel cosets and sharp
support count for compact families of outer factors. -/
def GeometryStatement : Prop :=
  CutoffStatement →
  let H := RestrictionSplitCentre.canonicalRationalSubgroup ℚ group
  let Z := RestrictionSplitCentre.canonicalSubgroup ℚ group
  Continuous ray ∧
  (∃ (C : Set Points) (u₀ : ℝ), IsCompact C ∧
    ∀ x : Points, ∃ h ∈ H, ∃ u ≥ u₀, InSiegel C u (h * x)) ∧
  ∀ C : Set Points, IsCompact C →
    (∃ L : ℝ, 0 ≤ L ∧ ∀ (u : ℝ) (x : Points), InSiegel C u x →
      |rootHeight x - u| ≤ L ∧ ∀ g : principal, g.val ∉ borel → rootHeight (g.val * x) ≤ L - u) ∧
    ∀ D : Set Points, IsCompact D →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u ≥ M, ∃ S : Finset principal,
        (S.card : ℝ) ≤ M * Real.exp u ∧ (∀ g ∈ S, g.val ∈ borel) ∧
        ∀ x y : Points, InSiegel C u x → InSiegel C u y →
          ∀ g : principal, (∃ z ∈ Z, z * (x⁻¹ * g.val * y) ∈ D) → g ∈ S

end Langlands.TraceFormula.GeometricKernel.GLTwo
