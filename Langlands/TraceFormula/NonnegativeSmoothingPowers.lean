import Langlands.TraceFormula.SplitSmoothingPowers

/-! # Positivity under compact convolution powers -/

noncomputable section

open MeasureTheory Langlands.Hecke

namespace Langlands.TraceFormula

variable {GroupType : Type*} [Group GroupType] [TopologicalSpace GroupType]
  [IsTopologicalGroup GroupType] [MeasurableSpace GroupType] (haar : Measure GroupType)

/-- Convolution powers preserve nonnegative real values, and preserve positivity
at any point when the original test is positive there and at the identity. -/
def NonnegativeSmoothingPowersStatement : Prop :=
  ∀ [BorelSpace GroupType] [T2Space GroupType] [LocallyCompactSpace GroupType]
    [SecondCountableTopology GroupType] [haar.IsHaarMeasure],
  ∀ (test : GroupType → ℂ), Continuous test → HasCompactSupport test →
    (∀ point, 0 ≤ (test point).re ∧ (test point).im = 0) →
    ∀ steps : ℕ,
      let power := positiveConvolutionPower haar test steps
      (∀ point, 0 ≤ (power point).re ∧ (power point).im = 0) ∧
      (∀ point, 0 < (test 1).re → 0 < (test point).re → 0 < (power point).re)

theorem nonnegativeSmoothingPowers : NonnegativeSmoothingPowersStatement haar := by
  intro _ _ _ _ _ test hContinuous hSupport hNonnegative steps
  induction steps with
  | zero =>
    simpa only [positiveConvolutionPower_zero] using
      And.intro hNonnegative (fun point (_ : 0 < (test 1).re) positivity => positivity :
        ∀ point, 0 < (test 1).re → 0 < (test point).re → 0 < (test point).re)
  | succ steps ih =>
    dsimp only at ih ⊢
    rw [positiveConvolutionPower_succ haar hContinuous hSupport]
    let power := positiveConvolutionPower haar test steps
    have hPower := (positiveConvolutionPower_continuous_hasCompactSupport
      haar hContinuous hSupport steps).1
    let weight (point pivot : GroupType) := test pivot * power (pivot⁻¹ * point)
    have hWeight (point : GroupType) : Continuous (weight point) :=
      hContinuous.mul (hPower.comp (continuous_inv.mul continuous_const))
    have hIntegral (point : GroupType) : Integrable (weight point) haar :=
      (hWeight point).integrable_of_hasCompactSupport hSupport.mul_right
    have hRe (point : GroupType) :
        (convolutionIntegral haar test power point).re = ∫ pivot, (weight point pivot).re ∂haar :=
      (integral_re (hIntegral point)).symm
    have hIm (point : GroupType) :
        (convolutionIntegral haar test power point).im = ∫ pivot, (weight point pivot).im ∂haar :=
      (integral_im (hIntegral point)).symm
    have hWeightRe (point pivot : GroupType) :
        (weight point pivot).re = (test pivot).re * (power (pivot⁻¹ * point)).re := by
      simp only [weight, Complex.mul_re, (hNonnegative pivot).2, zero_mul, sub_zero]
    have hWeightNonnegative (point pivot : GroupType) : 0 ≤ (weight point pivot).re := by
      rw [hWeightRe]
      exact mul_nonneg (hNonnegative pivot).1 (ih.1 (pivot⁻¹ * point)).1
    have hWeightIm (point pivot : GroupType) : (weight point pivot).im = 0 := by
      have hPowerIm : (power (pivot⁻¹ * point)).im = 0 := (ih.1 (pivot⁻¹ * point)).2
      simp only [weight, Complex.mul_im, (hNonnegative pivot).2, hPowerIm,
        mul_zero, zero_mul, add_zero]
    refine ⟨fun point => ⟨?_, ?_⟩, fun point hIdentity hPoint => ?_⟩
    · rw [hRe]
      exact integral_nonneg (hWeightNonnegative point)
    · rw [hIm]
      simp only [hWeightIm, integral_zero]
    · rw [hRe]
      apply integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp (hWeight point))
        (hIntegral point).re (hWeightNonnegative point) (x := 1)
      change (weight point 1).re ≠ 0
      rw [hWeightRe, inv_one, one_mul]
      exact (mul_pos hIdentity (ih.2 point hIdentity hPoint)).ne'

end Langlands.TraceFormula
