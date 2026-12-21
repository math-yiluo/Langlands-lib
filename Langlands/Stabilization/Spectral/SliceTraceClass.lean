import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Normalized
import Langlands.Analysis.TraceNormBoundsStatement

/-! # Trace class on the zero-height slice from frequency estimates -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

universe u v w

/-- An integrable bound for the trace norms of the frequency compressions
gives the full `FourierInput`, including trace class on the zero slice. -/
def SliceTraceClassStatement : Prop :=
  TraceNormBoundsStatement.{u,u,u,u,0} →
  ∀ {G : Type v} [Group G] [MeasurableSpace G] (μ : Measure G) [SFinite μ]
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ)
    {F : G × V → ℂ} (hF : Integrable F (μ.prod volume))
    (hFh : Integrable (fun z : G × V => heightFourier F z.2 z.1) (μ.prod volume))
    (h0 : ∀ᵐ g ∂μ, ContinuousAt (fun a => F (g, a)) 0)
    (W : Submodule ℂ H) [CompleteSpace W] (U : H →L[ℂ] H)
    {s : Set W} (b : HilbertBasis s ℂ W),
    let T := fun p => summandCompression W (heightTwistedOperator μ hρ hm hF p ∘L U)
    (∀ p, IsTraceClass (T p)) →
    (∃ g : V → ℝ, Integrable g ∧ ∀ᵐ p, traceNormIn b (T p) ≤ g p) →
    FourierInput μ hρ hm hF hFh h0 W U b

end Langlands.Stabilization.Spectral
