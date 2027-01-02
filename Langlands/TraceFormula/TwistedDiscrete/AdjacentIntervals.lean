import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Weighted integrals from mass estimates on unit intervals -/

set_option autoImplicit false
open MeasureTheory

namespace Langlands.TraceFormula.TwistedDiscrete

/-- An exponent two larger than the polynomial growth of the interval masses
suffices on the full spectral line. The constant is uniform in the function
and the multiplicative bound. -/
def AdjacentIntervalsStatement : Prop :=
  ∀ q : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ → ℝ) (B : ℝ), 0 ≤ B →
    (∀ᵐ t ∂volume, 0 ≤ g t) →
    (∀ k : ℤ, IntegrableOn g (Set.Ico (k : ℝ) (k + 1))) →
    (∀ k : ℤ, (∫ t in Set.Ico (k : ℝ) (k + 1), g t) ≤ B * (1 + |(k : ℝ)|) ^ q) →
    Integrable (fun t => g t / (1 + |t|) ^ (q + 2)) ∧
    (∫ t, g t / (1 + |t|) ^ (q + 2)) ≤ C * B

end Langlands.TraceFormula.TwistedDiscrete
