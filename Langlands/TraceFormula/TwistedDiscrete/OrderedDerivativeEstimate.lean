import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Mul

/-! # The norm of an ordered product of adjacent derivatives -/

noncomputable section
set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

/-- Transport each derivative back to the base block and multiply in tuple order.
The projected covolume and the factorial are external coefficients. -/
def orderedDerivative {m : ℕ} {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : Fin m → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    (L : ∀ i, V → G i →L[ℂ] E) (M : ∀ i, ℂ → F i →L[ℂ] G i)
    (R : ∀ i, V → E →L[ℂ] F i) (s : Fin m → V → ℝ) (x : V) : E →L[ℂ] E :=
  (List.ofFn fun i : Fin m => (L i x).comp
    ((deriv (M i) ((s i x : ℂ) * Complex.I)).comp (R i x))).prod

/-- Continuity and the product majorant on a single block, including an empty tuple. -/
def OrderedDerivativeEstimateStatement : Prop :=
  ∀ {m : ℕ} {V E : Type*} [TopologicalSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : Fin m → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    (L : ∀ i, V → G i →L[ℂ] E) (M : ∀ i, ℂ → F i →L[ℂ] G i)
    (R : ∀ i, V → E →L[ℂ] F i) (s : Fin m → V → ℝ),
    (∀ i, Continuous (L i)) → (∀ i, Continuous (R i)) → (∀ i, Continuous (s i)) →
    (∀ i, Continuous fun t : ℝ => deriv (M i) ((t : ℂ) * Complex.I)) →
    (∀ i x, ‖L i x‖ ≤ 1) → (∀ i x, ‖R i x‖ ≤ 1) →
    Continuous (orderedDerivative L M R s) ∧ ∀ x, ‖orderedDerivative L M R s x‖ ≤
      ∏ i, ‖deriv (M i) ((s i x : ℂ) * Complex.I)‖

end Langlands.TraceFormula.TwistedDiscrete
