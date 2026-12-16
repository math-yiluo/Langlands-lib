import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Metrizable.Urysohn

/-! # Separating coefficients of a convergent sum of orbital measures -/

noncomputable section
set_option autoImplicit false
namespace Langlands.TraceFormula

open MeasureTheory
open scoped CompactlySupported ENNReal

variable {ι X : Type*} [MeasurableSpace X]

/-- Each measure gives positive mass to some measurable set null for all the others. -/
def HasSeparatingSets (μ : ι → Measure X) : Prop :=
  ∀ i, ∃ s, MeasurableSet s ∧ μ i s ≠ 0 ∧ ∀ j, j ≠ i → μ j s = 0

namespace HasSeparatingSets
variable {μ : ι → Measure X}

theorem of_disjoint {s : ι → Set X} (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (hn : ∀ i, μ i ≠ 0)
    (hc : ∀ i, μ i (s i)ᶜ = 0) : HasSeparatingSets μ := by
  intro i
  refine ⟨s i, hs i, ?_, fun j hj => measure_mono_null (hd hj).symm.subset_compl_right (hc j)⟩
  have e := measure_add_measure_compl (μ := μ i) (hs i)
  rw [hc i, add_zero] at e
  rw [e]
  exact Measure.measure_univ_ne_zero.mpr (hn i)

private def positiveSum (μ : ι → Measure X) (c : ι → ℝ) : Measure X :=
  Measure.sum fun i => ENNReal.ofReal (c i) • μ i

private theorem positiveSum_apply (c : ι → ℝ) {i : ι} {s : Set X}
    (hs : MeasurableSet s) (hz : ∀ j, j ≠ i → μ j s = 0) :
    positiveSum μ c s = ENNReal.ofReal (c i) * μ i s := by
  rw [positiveSum, Measure.sum_apply _ hs, tsum_eq_single i]
  · rfl
  · intro j hj
    rw [Measure.smul_apply, hz j hj, smul_zero]

variable [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [BorelSpace X]
  [∀ i, IsFiniteMeasureOnCompacts (μ i)]

private theorem finite_positiveSum {c : ι → ℝ}
    (h : ∀ f : C_c(X, ℝ), Summable (fun i => c i * ∫ x, f x ∂μ i)) :
    IsFiniteMeasureOnCompacts (positiveSum μ c) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨g, hg, -, hgc, hgn⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  let f : C_c(X, ℝ) := ⟨g, hgc⟩
  rw [positiveSum, Measure.sum_apply _ hK.measurableSet]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) (h f).abs.tsum_ofReal_lt_top
  intro i
  rw [Measure.smul_apply, smul_eq_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_abs_self _))
  rw [ofReal_integral_eq_lintegral_ofReal f.integrable (ae_of_all _ fun x => (hgn x).1)]
  calc μ i K = ∫⁻ x, K.indicator 1 x ∂μ i := (lintegral_indicator_one hK.measurableSet).symm
       _ ≤ _ := by
         refine lintegral_mono fun x => ?_
         by_cases hx : x ∈ K
         · rw [Set.indicator_of_mem hx]
           change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (g x)
           rw [hg hx, Pi.one_apply, ENNReal.ofReal_one]
         · rw [Set.indicator_of_notMem hx]
           exact zero_le

omit [LocallyCompactSpace X] [T2Space X] [∀ i, IsFiniteMeasureOnCompacts (μ i)] in
private theorem integral_positiveSum (c : ι → ℝ) [IsFiniteMeasureOnCompacts (positiveSum μ c)]
    (f : C_c(X, ℝ)) : HasSum (fun i => max (c i) 0 * ∫ x, f x ∂μ i)
      (∫ x, f x ∂positiveSum μ c) := by
  have hi : Integrable f (positiveSum μ c) := f.integrable
  unfold positiveSum at hi ⊢
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal', smul_eq_mul] using
    hasSum_integral_measure hi

variable [SecondCountableTopology X]

theorem eq_zero_real (hμ : HasSeparatingSets μ) {c : ι → ℝ}
    (h : ∀ f : C_c(X, ℝ), HasSum (fun i => c i * ∫ x, f x ∂μ i) 0) (i : ι) : c i = 0 := by
  have hp := finite_positiveSum (μ := μ) (c := c) fun f => (h f).summable
  have hm := finite_positiveSum (μ := μ) (c := -c) fun f => by
    simpa only [Pi.neg_apply, neg_mul] using (h f).summable.neg
  have he : positiveSum μ c = positiveSum μ (-c) := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    apply sub_eq_zero.mp
    refine HasSum.unique (((integral_positiveSum (μ := μ) c f).sub
      (integral_positiveSum (μ := μ) (-c) f))) ((h f).congr_fun fun j => ?_)
    rw [← sub_mul, Pi.neg_apply]
    congr 1
    rcases le_total (c j) 0 with hj | hj
    · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]
    · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
  obtain ⟨s, hs, hi, hz⟩ := hμ i
  have e := congrArg (fun ν : Measure X => ν s) he
  rw [positiveSum_apply c hs hz, positiveSum_apply (-c) hs hz, Pi.neg_apply] at e
  rcases le_total (c i) 0 with ha | ha
  · rw [ENNReal.ofReal_eq_zero.mpr ha, zero_mul] at e
    exact le_antisymm ha (neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp
      ((mul_eq_zero.mp e.symm).resolve_right hi)))
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr ha), zero_mul] at e
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hi)) ha

/-- Unconditional convergence for each test suffices, including for an infinite family. -/
theorem eq_zero (hμ : HasSeparatingSets μ) {c : ι → ℂ}
    (h : ∀ f : C_c(X, ℂ), HasSum (fun i => c i * ∫ x, f x ∂μ i) 0) (i : ι) : c i = 0 := by
  have hr (f : C_c(X, ℝ)) : HasSum (fun j => c j * (↑(∫ x, f x ∂μ j) : ℂ)) 0 := by
    let g : C(ℝ, ℂ) := ⟨Complex.ofReal, Complex.continuous_ofReal⟩
    have hg : g 0 = 0 := Complex.ofReal_zero
    refine (h (f.compLeft g)).congr_fun fun j => ?_
    simp only [CompactlySupportedContinuousMap.compLeft_apply hg]
    change _ = c j * ∫ x, (f x : ℂ) ∂μ j
    rw [integral_complex_ofReal]
  apply Complex.ext
  · exact hμ.eq_zero_real (c := fun j => (c j).re) (fun f => by
      simpa [Complex.mul_re] using Complex.hasSum_re (hr f)) i
  · exact hμ.eq_zero_real (c := fun j => (c j).im) (fun f => by
      simpa [Complex.mul_im] using Complex.hasSum_im (hr f)) i

section Parametrized
variable {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, SigmaCompactSpace (Y i)]
  [∀ i, MeasurableSpace (Y i)] [∀ i, OpensMeasurableSpace (Y i)]
  {ν : ∀ i, Measure (Y i)} {π : ∀ i, Y i → X}

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem of_maps (hν : ∀ i, ν i ≠ 0) (hπ : ∀ i, Continuous (π i))
    (hd : ∀ i j, i ≠ j → ∀ y z, π i y ≠ π j z) :
    HasSeparatingSets (fun i => (ν i).map (π i)) := by
  have hm (i) : MeasurableSet (Set.range (π i)) := by
    obtain ⟨S, hS, he⟩ := isSigmaCompact_range (hπ i)
    rw [← he]
    exact MeasurableSet.iUnion fun k => (hS k).measurableSet
  apply of_disjoint hm
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ ⟨y, hy⟩ ⟨z, hz⟩ => hd i j hij y z (hy.trans hz.symm)
  · exact fun i => (Measure.map_ne_zero_iff (hπ i).measurable.aemeasurable).mpr (hν i)
  · intro i
    rw [Measure.map_apply (hπ i).measurable (hm i).compl]
    simp

/-- Extract coefficients directly from integrals over varying orbit parameter spaces. -/
theorem eq_zero_of_maps (hν : ∀ i, ν i ≠ 0) (hπ : ∀ i, Continuous (π i))
    (hd : ∀ i j, i ≠ j → ∀ y z, π i y ≠ π j z)
    [∀ i, IsFiniteMeasureOnCompacts ((ν i).map (π i))] {c : ι → ℂ}
    (h : ∀ f : C_c(X, ℂ), HasSum (fun i => c i * ∫ y, f (π i y) ∂ν i) 0) (i : ι) : c i = 0 := by
  refine (of_maps hν hπ hd).eq_zero (fun f => (h f).congr_fun fun j => ?_) i
  exact congrArg (c j * ·) (integral_map (hπ j).measurable.aemeasurable
    f.continuous.aestronglyMeasurable)

end Parametrized
end HasSeparatingSets
end Langlands.TraceFormula
