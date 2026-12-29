import Langlands.TraceFormula.TwistedDiscrete.RapidTraceMoments

/-! # Smooth inverse Fourier transforms summed over spectral labels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace ContDiff

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete.RapidTraces

variable {J : Type*} {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  {t : J → A → ℂ}

/-- Total frequency trace of a family of selected terms. -/
def total (t : J → A → ℂ) (p : A) : ℂ := ∑' j, t j p

theorem summable_norm (ht : RapidTraces t) (p : A) : Summable (fun j => ‖t j p‖) := by
  obtain ⟨c, hc, -, h⟩ := ht.decay 0
  exact hc.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by simpa using h j p

/-- The same countable set contains all nonzero terms at all frequencies. -/
theorem countable_active (ht : RapidTraces t) : Set.Countable (Function.support t) := by
  obtain ⟨c, hc, -, h⟩ := ht.decay 0
  apply hc.countable_support.mono
  intro j hj
  change c j ≠ 0
  intro hz
  apply hj
  ext p
  exact norm_le_zero_iff.mp (by simpa only [hz, zero_mul] using h j p)

private theorem total_eq {A : Type*} (t : J → A → ℂ) (p : A) :
    total t p = ∑' j : Function.support t, t j.val p := by
  symm
  refine tsum_subtype_eq_of_support_subset (s := Function.support t) (f := fun j => t j p) ?_
  intro j hj he
  exact hj (congrFun he p)

theorem total_majorant (ht : RapidTraces t) : RapidMajorant (fun p => ‖total t p‖) := by
  have : Countable (Function.support t) := ht.countable_active.to_subtype
  refine ⟨?_, fun p => norm_nonneg _, fun n => ?_⟩
  · simp_rw [total_eq]
    exact (AEStronglyMeasurable.tsum fun i : Function.support t => ht.measurable i.val).norm
  obtain ⟨c, hc, hn, h⟩ := ht.decay n
  refine ⟨∑' j, c j, tsum_nonneg hn, fun p => ?_⟩
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (ht.summable_norm p)).trans
    ((ht.summable_norm p).tsum_le_tsum (fun j => h j p) (hc.mul_right _))

/-- The inverse Fourier transform commutes with the full sum over labels. -/
theorem fourierInv_total (ht : RapidTraces t) (X : A) :
    𝓕⁻ (total t) X = ∑' j, 𝓕⁻ (t j) X := by
  let I := Function.support t
  have : Countable I := ht.countable_active.to_subtype
  have hr : (∑' j, 𝓕⁻ (t j) X) = ∑' j : I, 𝓕⁻ (t j.val) X := by
    symm
    refine tsum_subtype_eq_of_support_subset (s := I) (f := fun j => 𝓕⁻ (t j) X) ?_
    intro j hj hz
    apply hj
    change 𝓕⁻ (t j) X = 0
    rw [hz]
    simp [Real.fourierInv_eq]
  let φ := fun p => (𝐞 ⟪p, X⟫ : ℂ)
  have hm : Continuous φ := by unfold φ; fun_prop
  have hi (j : I) : Integrable (fun p => φ p * t j.val p) :=
    (ht.absolute.1 j.val).bdd_mul hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (Circle.norm_coe _).le)
  have hs : Summable (fun j : I => ∫ p, ‖φ p * t j.val p‖) := by
    simp only [φ, norm_mul, Circle.norm_coe, one_mul]
    exact ht.absolute.2.subtype I
  rw [hr]
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, total_eq, ← tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm hi hs).symm

/-- Smoothness of the sum follows by taking moments of the total frequency
trace, so no termwise differentiation theorem is needed. -/
theorem contDiff_sum (ht : RapidTraces t) : ContDiff ℝ ∞ (fun X => ∑' j, 𝓕⁻ (t j) X) := by
  have h := Real.contDiff_fourier (f := total t) (N := ⊤) (fun k _ => ht.total_majorant.moment k)
  simp_rw [← ht.fourierInv_total, Real.fourierInv_eq_fourier_neg]
  exact h.comp contDiff_id.neg

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete.RapidTraces
