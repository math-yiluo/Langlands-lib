import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TensorFourierInputStatement

/-! # Trace estimates and evaluation for a separated height test -/

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped FourierTransform

universe uG uV uH uB

/-- The height transform scales the compression by `𝓕 b p`. Its absolute diagonal
integrals are summable in any Hilbert basis of the subspace. -/
theorem tensorFourierInput : TensorFourierInputStatement.{uG, uV, uH, uB} := by
  intro G _ _ μ _ V _ _ _ _ _ H _ _ _ ρ hρ hm f hf b hb hbh hb0 W _ U β e T F t hT
  have hFh : Integrable (fun z : G × V => heightFourier F z.2 z.1) (μ.prod volume) := by
    refine (hf.mul_prod hbh).congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [F]
    rw [heightFourier_mul, mul_comm]
  have h0 : ∀ᵐ g ∂μ, ContinuousAt (fun a => F (g, a)) 0 :=
    Filter.Eventually.of_forall fun g => continuousAt_const.mul hb0
  have hscale (c : ℂ) :
      summandCompression W ((c • integratedOperator μ hρ hm f hf) ∘L U) = c • T := by
    simp only [T, summandCompression, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  have hp (p : V) : summandCompression W (heightTwistedOperator μ hρ hm (hf.mul_prod hb) p ∘L U) =
      𝓕 b p • T := by
    rw [heightTwistedOperator_mul μ hρ hm hf hb, hscale]
  have ht : t = fun p => 𝓕 b p * operatorTrace T := by
    funext p
    dsimp only [t]
    rw [hp, operatorTrace_smul _ _ hT]
  refine ⟨⟨hFh, h0, ?_, ?_, ?_⟩, ?_⟩
  · intro p
    rw [hp]
    exact isTraceClass_smul _ _ hT
  · have hslice : integratedOperator μ hρ hm (fun g => F (g, 0))
        (integrable_slice μ (hf.mul_prod hb) hFh h0) = b 0 • integratedOperator μ hρ hm f hf := by
      ext y
      rw [integratedOperator_apply, smul_apply, integratedOperator_apply, ← integral_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only [F]
      rw [mul_comm, mul_smul]
    rw [hslice, hscale]
    exact isTraceClass_smul _ _ hT
  · refine ((operatorTraceBasis W T β e hT).1.mul_left (∫ p, ‖𝓕 b p‖)).congr fun j => ?_
    simp only [T, inner_summandCompression, ContinuousLinearMap.comp_apply,
      heightTwistedOperator_mul μ hρ hm hf hb, smul_apply, inner_smul_right, norm_mul, integral_mul_const]
  · have hinv := hb.fourierInv_fourier_eq hbh hb0
    rw [Real.fourierInv_eq_fourier_neg, neg_zero, fourier_zero] at hinv
    rw [ht]
    exact ⟨hbh.mul_const _, by rw [integral_mul_const, hinv], by simp only [fourier_zero]⟩

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
