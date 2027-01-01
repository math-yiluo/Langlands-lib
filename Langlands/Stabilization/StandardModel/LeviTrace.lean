import Langlands.Analysis.HilbertSumTraceStatement
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integrated trace on the fixed summands of an induced representation -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

namespace Langlands.Stabilization.StandardModel
universe u v i k
namespace LeviTrace

variable {V : Type v} [MeasurableSpace V] (μ : Measure V)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (B : V → E →L[ℂ] E) {I : Type i} (raw : I → ℂ)

/-- The trace of one compression at a height frequency. -/
def diagonal (W : Submodule ℂ E) [CompleteSpace W] (p : V) : ℂ :=
  operatorTrace (W.orthogonalProjectionOnto ∘L B p ∘L W.subtypeL)

/-- An orthogonal decomposition with specified occurrences and vanishing
orthogonal projections for all other summands. -/
structure Decomposition where
  K : Type k
  W : K → Submodule ℂ E
  [closed : ∀ j, CompleteSpace (W j)]
  total : IsHilbertSum ℂ (fun j => W j) (fun j => (W j).subtypeₗᵢ)
  fixed : I ↪ K
  [countable : Countable I]
  traceClass : ∀ᵐ p ∂μ, IsTraceClass (B p)
  moved : ∀ᵐ p ∂μ, ∀ j, j ∉ Set.range fixed → ∀ x : W j, B p x ∈ (W j)ᗮ
  measurable : ∀ j, AEStronglyMeasurable (diagonal B (W (fixed j))) μ
  bound : Integrable (fun p => ∑' j, ‖diagonal B (W (fixed j)) p‖) μ
  occurrence : ∀ j, (∫ p, diagonal B (W (fixed j)) p ∂μ) = raw j

attribute [instance] Decomposition.closed

end LeviTrace

def LeviTraceStatement : Prop :=
  ∀ {V : Type v} [MeasurableSpace V] (μ : Measure V)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (B : V → E →L[ℂ] E) {I : Type i} (raw : I → ℂ),
    LeviTrace.Decomposition.{u,v,i,k} μ B raw → HasSum raw (∫ p, operatorTrace (B p) ∂μ)

end Langlands.Stabilization.StandardModel
