import Langlands.TraceFormula.Local.ConstantTerm.Parabolic
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest

/-! # The normalized constant term as a linear map on Schwartz–Bruhat functions -/

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer Langlands.HarmonicAnalysis

universe u v w z

/-- The normalized constant term determines a unique complex-linear map on Schwartz–Bruhat
functions for a locally constant modulus and a continuous complex-valued character. -/
theorem constantTermSchwartz : ConstantTermSchwartzStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C P h dg _ dm _ ω hω
  have hμ : P.IsProductHaar (P.radicalMeasure dg dm) ∨ P.radicalMeasure dg dm = 0 := by
    unfold IwasawaChart.radicalMeasure
    split
    next hex => exact Or.inl hex.choose_spec.1
    next => exact Or.inr rfl
  have hex : ∃ T : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y,
      ∀ f y, T f y = P.constantTerm dg dm ω f y := by
    rcases hμ with ⟨du, hdu, dk, hdk, hprod⟩ | hzero
    · obtain ⟨T, hT, -⟩ := parabolicTest B C (P.parabolicChart h du dk) ω hω
      refine ⟨T, fun f y => ?_⟩
      rw [LeviChart.constantTerm, hprod]
      exact hT f y
    · refine ⟨0, fun f y => ?_⟩
      change (0 : ℂ) = _
      rw [LeviChart.constantTerm, hzero, integral_zero_measure, mul_zero]
  obtain ⟨T, hT⟩ := hex
  refine ⟨T, hT, fun S hS => ?_⟩
  ext f y
  exact (hS f y).trans (hT f y).symm

end Langlands.TraceFormula.Local.ConstantTerm
