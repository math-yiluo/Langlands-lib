import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

/-! # One-variable factors for the twisted spectral estimate -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.TraceFormula.TwistedDiscrete

/-- For a block of the standard global intertwiner with the target parabolic
positive at the chosen root, differentiate in the complex coroot coordinate
before evaluating at `t * I`. -/
def adjacentNorm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (M : ℂ → E →L[ℂ] F) (t : ℝ) : ℝ :=
  ‖deriv M ((t : ℂ) * Complex.I)‖

/-- The one-variable input to `SpectralProductBoundStatement`. The constants and
exponents may depend on the adjacent wall, and are uniform in the block index. -/
def AdjacentBounds {J : Type*} {m : ℕ} (D : J → ℝ) (g : J → Fin m → ℝ → ℝ) : Prop :=
  (∀ j i t, 0 ≤ g j i t) ∧ (∀ j i, Measurable (g j i)) ∧
    ∃ (N b : Fin m → ℕ) (B : Fin m → ℝ), (∀ i, 0 ≤ B i) ∧
      (∀ j i, Integrable (fun t => g j i t / (1 + |t|) ^ N i)) ∧
      (∀ j i, (∫ t, g j i t / (1 + |t|) ^ N i) ≤ B i * D j ^ b i)

end Langlands.TraceFormula.TwistedDiscrete
