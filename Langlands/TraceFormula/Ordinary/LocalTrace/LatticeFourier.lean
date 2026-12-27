import Langlands.HarmonicAnalysis.TorusFourierInversion

/-! # Integration over the unitary twists of a lattice -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.HarmonicAnalysis.TorusFourier
open scoped ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.LocalTrace.LatticeFourier

variable {J : Type*} [Fintype J] {a b : (J → ℤ) → ℂ}

/-- The transform of the values on the lattice, in inverse character coordinates. -/
def series (a : (J → ℤ) → ℂ) (z : J → Circle) : ℂ :=
  ∑' n, a n * conj (torusCharacter n z)

theorem continuous_series (ha : Summable fun n => ‖a n‖) : Continuous (series a) := by
  unfold series
  refine continuous_tsum (fun n => continuous_const.mul
    (Complex.continuous_conj.comp (continuous_torusCharacter n))) ha ?_
  intro n z
  rw [norm_mul, RCLike.norm_conj, norm_torusCharacter, mul_one]

theorem hasSum_series (ha : Summable fun n => ‖a n‖) (z : J → Circle) :
    HasSum (fun n => a n * conj (torusCharacter n z)) (series a z) := by
  refine (Summable.of_norm_bounded ha ?_).hasSum
  intro n
  rw [norm_mul, RCLike.norm_conj, norm_torusCharacter, mul_one]

variable (μ : Measure (J → Circle)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [μ.IsMulLeftInvariant] in
theorem integrable_pair (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) :
    Integrable (fun z => series a z * conj (series b z)) μ :=
  ((continuous_series ha).mul
    (Complex.continuous_conj.comp (continuous_series hb))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Haar integration against the second transform selects equal lattice indices. -/
theorem integral_pair (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) :
    ∫ z, series a z * conj (series b z) ∂μ = ∑' n, a n * conj (b n) := by
  classical
  let F := fun n z => series a z * torusCharacter n z * conj (b n)
  have hi : ∀ n, Integrable (F n) μ := fun n =>
    (integrable_mul_torusCharacter μ (continuous_series ha) n).mul_const _
  have hs : Summable fun n => ∫ z, ‖F n z‖ ∂μ := by
    simp only [F, norm_mul, RCLike.norm_conj, norm_torusCharacter, mul_one, integral_mul_const]
    exact hb.mul_left _
  have hpt (z : J → Circle) : series a z * conj (series b z) = ∑' n, F n z := by
    rw [show series b z = _ from (hasSum_series hb z).tsum_eq.symm,
      Complex.conj_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [F, map_mul, starRingEnd_self_apply]
    ring
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro n
  unfold F
  rw [integral_mul_const]
  have hc : ∫ z, series a z * torusCharacter n z ∂μ = a n := by
    simpa [torusFourierCoeff, series] using torusFourierCoeff_tsum μ ha n
  rw [hc]

theorem integral_norm_sq (ha : Summable fun n => ‖a n‖) :
    ∫ z, ‖series a z‖ ^ 2 ∂μ = ∑' n, ‖a n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_tsum]
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq] using integral_pair μ ha ha

/-- A summable majorant after summing the squared coefficients over discrete parameters. -/
theorem integral_norm_pair_le (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) :
    ∫ z, ‖series a z * conj (series b z)‖ ∂μ ≤
      (∑' n, ‖a n‖ ^ 2) + ∑' n, ‖b n‖ ^ 2 := by
  have hi {c : (J → ℤ) → ℂ} (hc : Summable fun n => ‖c n‖) :
      Integrable (fun z => ‖series c z‖ ^ 2) μ :=
    ((continuous_series hc).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_norm_sq μ ha, ← integral_norm_sq μ hb, ← integral_add (hi ha) (hi hb)]
  refine integral_mono (integrable_pair μ ha hb).norm ((hi ha).add (hi hb)) ?_
  intro z
  simp only [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖series a z‖ - ‖series b z‖)]

end Langlands.TraceFormula.Ordinary.LocalTrace.LatticeFourier
