import Langlands.TraceFormula.TwistedDiscrete.AdjacentBounds
import Langlands.TraceFormula.TwistedDiscrete.AdjacentVariation

/-! # Reassembling a global derivative from normalized matrix coefficients -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace Langlands.TraceFormula.TwistedDiscrete

namespace Adjacent

/-- Norm of the logarithmic derivative of the scalar normalizing factor. -/
def scalarSpeed (n : ℂ → ℂ) (t : ℝ) : ℝ :=
  ‖deriv n (t * Complex.I) / n (t * Complex.I)‖

/-- The scalar part of the normalization on a family of blocks. -/
def ScalarControl {J : Type*} (D : J → ℝ) (n : J → ℂ → ℂ) : Prop :=
  (∀ j (t : ℝ), AnalyticAt ℂ (n j) (t * Complex.I) ∧ ‖n j (t * Complex.I)‖ = 1) ∧
  ∃ (N b : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ j,
    Integrable (fun t => scalarSpeed (n j) t / (1 + |t|) ^ N) ∧
    (∫ t, scalarSpeed (n j) t / (1 + |t|) ^ N) ≤ B * D j ^ b

/-- A compressed matrix expansion of the full family, separating the global scalar.
`B` bounds all finite degrees, `L` bounds the other degrees and the number of terms. -/
def HasExpansion {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {p : ℕ} (w : Fin p → Parameter) (B L : ℝ)
    (n : ℂ → ℂ) (Φ : ℂ → U →L[ℂ] V) : Prop :=
  ∃ (r : ℕ) (A : Fin r → U →L[ℂ] V) (f : Fin r → (i : Fin p) → Entry (w i)),
    ↑r ≤ L ∧ (∀ a, ‖A a‖ ≤ 1) ∧
    (∀ a i, ((f a i).degree : ℝ) ≤ (match w i with
      | .line => L
      | .circle _ _ => B)) ∧
    ∀ᵐ t : ℝ ∂volume, Φ (t * Complex.I) =
      n (t * Complex.I) • ∑ a, (∏ i, (f a i).value (t * Complex.I)) • A a

/-- Polynomial size and degree at a fixed finite list of places. -/
def NormalizedFamily {J : Type*} (D : J → ℝ) (n : J → ℂ → ℂ)
    {U V : J → Type*} [∀ j, NormedAddCommGroup (U j)] [∀ j, NormedSpace ℂ (U j)]
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℂ (V j)]
    (Φ : ∀ j, ℂ → U j →L[ℂ] V j) : Prop :=
  ∃ (p : ℕ) (w : Fin p → Parameter) (B : ℝ) (b : ℕ), 0 < B ∧
    ∀ j, HasExpansion w B (B * D j ^ b) (n j) (Φ j)

end Adjacent

/-- The full derivative estimate, given scalar control and a polynomial-size
expansion in normalized rational entries. -/
def AdjacentAssemblyStatement : Prop :=
  ∀ {J : Type*} (D : J → ℝ) (n : J → ℂ → ℂ)
    {U V : J → Type*} [∀ j, NormedAddCommGroup (U j)] [∀ j, NormedSpace ℂ (U j)]
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℂ (V j)]
    [∀ j, FiniteDimensional ℂ (U j)] [∀ j, FiniteDimensional ℂ (V j)]
    (Φ : ∀ j, ℂ → U j →L[ℂ] V j), (∀ j, 1 ≤ D j) →
    (∀ j (t : ℝ), AnalyticAt ℂ (Φ j) (t * Complex.I)) →
    Adjacent.ScalarControl D n → Adjacent.NormalizedFamily D n Φ →
    ∃ (N b : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ j,
      Integrable (fun t => adjacentNorm (Φ j) t / (1 + |t|) ^ N) ∧
      (∫ t, adjacentNorm (Φ j) t / (1 + |t|) ^ N) ≤ B * D j ^ b

end Langlands.TraceFormula.TwistedDiscrete
