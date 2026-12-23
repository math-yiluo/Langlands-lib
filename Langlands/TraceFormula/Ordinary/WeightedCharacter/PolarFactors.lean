import Langlands.TraceFormula.Ordinary.WeightedCharacter.AxisRatio
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RegularNormalization

/-! # Opposite factors from a common rank-one pole clearing -/

noncomputable section
open Filter
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

/-- The inverse of a pole clearing times an analytic unit. Values at poles
use the convention `0⁻¹ = 0`. -/
def polarFactor (q u : ℂ → ℂ) (z : ℂ) : ℂ := (q z * u z)⁻¹

/-- Factor the inverse round-trip scalar on a neighborhood of the imaginary
axis when the common pole clearing has square dividing that scalar and the
corresponding norm bound holds. -/
def PolarFactorsStatement : Prop :=
  ∀ (q σ μ : ℂ → ℂ), AnalyticOnNhd ℂ q (Set.range axis) →
    AnalyticOnNhd ℂ σ (Set.range axis) →
    (∀ t, ∀ᶠ z in 𝓝 (axis t), μ z = q z ^ 2 * σ z) →
    (∀ t, ∀ᶠ x in 𝓝[≠] t, q (axis x) ≠ 0) →
    (∀ t, μ (axis t) = (‖μ (axis t)‖ : ℂ)) →
    (∃ C : ℝ, ∀ t, ‖q (axis t)‖ ^ 2 ≤ C * ‖μ (axis t)‖) →
    ∃ u v : ℂ → ℂ,
      AnalyticOnNhd ℂ u (Set.range axis) ∧ AnalyticOnNhd ℂ v (Set.range axis) ∧
      (∀ t, u (axis t) ≠ 0 ∧ v (axis t) ≠ 0 ∧
        ‖u (axis t)‖ ^ 2 = ‖σ (axis t)‖ ∧ ‖v (axis t)‖ ^ 2 = ‖σ (axis t)‖) ∧
      IsOppositePair (polarFactor q u) (polarFactor q v) ∧
      (∀ t, ∀ᶠ z in 𝓝 (axis t), μ z = (polarFactor q u z * polarFactor q v z)⁻¹) ∧
      ∀ t, q (axis t) ≠ 0 →
        RegularFactors (fun x => polarFactor q u (axis (t + x)))
          (fun x => polarFactor q v (axis (t + x))) (fun x => μ (axis (t + x)))

end Langlands.TraceFormula.Ordinary.WeightedCharacter
