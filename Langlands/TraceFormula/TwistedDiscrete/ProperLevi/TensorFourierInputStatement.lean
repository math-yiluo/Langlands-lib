import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Normalized

/-! # Fourier domination on a closed subspace for a separated height test -/

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped FourierTransform

universe uG uV uH uB

/-- One trace-class compression suffices for all height frequencies of `f ⊗ b`.
The integrated trace scales by `b 0`, while the trace at frequency zero scales by `∫ b`. -/
def TensorFourierInputStatement : Prop :=
  ∀ {G : Type uG} [Group G] [MeasurableSpace G] (μ : Measure G) [SFinite μ]
    {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ)
    {f : G → ℂ} (hf : Integrable f μ) {b : V → ℂ} (hb : Integrable b volume)
    (_ : Integrable (𝓕 b) volume) (_ : ContinuousAt b 0)
    (W : Submodule ℂ H) [CompleteSpace W] (U : H →L[ℂ] H)
    {β : Type uB} (e : HilbertBasis β ℂ W),
    let T := summandCompression W (integratedOperator μ hρ hm f hf ∘L U)
    let F := fun z : G × V => f z.1 * b z.2
    let t := fun p : V =>
      operatorTrace (summandCompression W (heightTwistedOperator μ hρ hm (hf.mul_prod hb) p ∘L U))
    IsTraceClass T →
      (∃ (hFh : Integrable (fun z : G × V => heightFourier F z.2 z.1) (μ.prod volume))
         (h0 : ∀ᵐ g ∂μ, ContinuousAt (fun a => F (g, a)) 0),
         FourierInput μ hρ hm (hf.mul_prod hb) hFh h0 W U e) ∧
      Integrable t volume ∧
      (∫ p, t p) = b 0 * operatorTrace T ∧
      t 0 = (∫ a, b a) * operatorTrace T

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
