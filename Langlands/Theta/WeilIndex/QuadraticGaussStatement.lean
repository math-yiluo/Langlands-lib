import Langlands.Theta.WeilIndex.OneDimensional

/-! # A Hilbert-symbol Gauss integral and the Weil index -/

open MeasureTheory
namespace Langlands.Theta
open HarmonicAnalysis LocalClassField

/-- For the nontrivial quadratic character `(a, ·)`, the stable integral of
    `(a, x) ψ(x)` on large balls is a positive multiple of `γ(ψ)/γ(aψ)`.
    The integrand can take any value at zero. -/
def QuadraticGaussStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (ψ : UnitaryAdditiveCharacter F)
    (a : Fˣ), ¬ IsSquare (a : F) → ∀ g : F → ℂ, Measurable g →
    (∀ x : Fˣ, g x = ((hilbertSymbol F a x : ℤ) : ℂ) * ψ.complex x) →
    ∃ r : ℝ, 0 < r ∧ ∃ s₀ : Fˣ, ∀ s : Fˣ, (s₀ : F) ∈ valuationBall s →
      ∫ x in valuationBall s, g x ∂μ = (r : ℂ) * (weilIndexOne ψ / weilIndexOne (ψ.scale a))

end Langlands.Theta
