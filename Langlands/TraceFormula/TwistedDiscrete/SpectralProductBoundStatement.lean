import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A spectral bound in independent projected coroot coordinates -/

set_option autoImplicit false

open MeasureTheory

namespace Langlands.TraceFormula.TwistedDiscrete

/-- Scalar reduction of the integrated trace-norm bound. The index `j` runs over
spectral blocks. There is one coordinate for each projected basis coroot. -/
def SpectralProductBoundStatement : Prop :=
  ∀ (J : Type*) [Countable J] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m a k : ℕ) (N b : Fin m → ℕ) (C : ℝ) (B : Fin m → ℝ)
    (D d : J → ℝ) (u : J → (Fin m → ℝ) → ℝ) (g : J → Fin m → ℝ → ℝ)
    (f : J → (Fin m → ℝ) → E),
    0 < C → (∀ i, 0 ≤ B i) → (∀ j, 1 ≤ D j) → (∀ j, 0 ≤ d j) →
    a + (∑ i, b i) + (∑ i, N i) ≤ k →
    Summable (fun j => d j / D j ^ a) →
    (∀ j x, D j + ‖x‖ ^ 2 ≤ C * u j x) →
    (∀ j i t, 0 ≤ g j i t) →
    (∀ j i, Integrable (fun t => g j i t / (1 + |t|) ^ N i)) →
    (∀ j i, (∫ t, g j i t / (1 + |t|) ^ N i) ≤ B i * D j ^ b i) →
    (∀ j, AEStronglyMeasurable (f j) volume) →
    (∀ j, ∀ᵐ x ∂volume, ‖f j x‖ ≤ d j / u j x ^ k * ∏ i, g j i (x i)) →
    (∀ j, Integrable (f j) ∧
      (∫ x, ‖f j x‖) ≤ (2 * C) ^ k * (∏ i, B i) * (d j / D j ^ a)) ∧
    (Summable fun j => ∫ x, ‖f j x‖) ∧
    (∀ᵐ x ∂volume, Summable fun j => ‖f j x‖) ∧
    Integrable (fun x => ∑' j, ‖f j x‖) ∧
    HasSum (fun j => ∫ x, f j x) (∫ x, ∑' j, f j x)

end Langlands.TraceFormula.TwistedDiscrete
