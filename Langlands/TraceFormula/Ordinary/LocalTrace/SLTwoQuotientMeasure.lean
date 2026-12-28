import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSlice

/-! # Recovering the diagonal quotient measure from the Weil identity -/

noncomputable section

open Matrix MeasureTheory
open scoped Pointwise ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace

section Slice

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {M : Subgroup G} {μ : Measure G} {ν : Measure M} {ρ : Measure (G ⧸ M)} {B : Set G}

/-- An integrable test supported in a slice reads off the real measure on the quotient. -/
theorem measureReal_sliceMeasure (hB : MeasurableSet B) (hν : ∀ y : G, ν {t : M | y * t.val ∈ B} = 1)
    (hw : ∀ φ : G → ℂ, Integrable φ μ → (∫ x, φ x ∂μ) = ∫ q, ∫ t, φ (q.out * t.val) ∂ν ∂ρ)
    {s : Set (G ⧸ M)} (hs : MeasurableSet s) (hf : sliceMeasure μ M B s < ∞) :
    (sliceMeasure μ M B).real s = ρ.real s := by
  let A := (QuotientGroup.mk ⁻¹' s) ∩ B
  have hA : MeasurableSet A := (hs.preimage QuotientGroup.measurable_coe).inter hB
  have he : sliceMeasure μ M B s = μ A := by
    rw [sliceMeasure, Measure.map_apply QuotientGroup.measurable_coe hs,
      Measure.restrict_apply (hs.preimage QuotientGroup.measurable_coe)]
  have hφ : Integrable (A.indicator (fun _ => (1 : ℂ))) μ :=
    (integrable_indicator_iff hA).mpr (integrableOn_const (he ▸ hf.ne))
  have hq (q : G ⧸ M) : (∫ t, A.indicator (fun _ => (1 : ℂ)) (q.out * t.val) ∂ν) =
      s.indicator (fun _ => (1 : ℂ)) q := by
    have hm : MeasurableSet {t : M | q.out * t.val ∈ B} :=
      hB.preimage (show Measurable (fun t : M => q.out * t.val) by fun_prop)
    by_cases h : q ∈ s
    · have he' : (fun t : M => A.indicator (fun _ => (1 : ℂ)) (q.out * t.val)) =
          {t : M | q.out * t.val ∈ B}.indicator (fun _ => (1 : ℂ)) := by
        funext t
        by_cases ht : q.out * t.val ∈ B <;>
          simp [A, ht, QuotientGroup.mk_mul_of_mem _ t.property, h]
      rw [he', integral_indicator_const _ hm, measureReal_def, hν, ENNReal.toReal_one, one_smul,
        Set.indicator_of_mem h]
    · simp [A, Set.indicator, QuotientGroup.mk_mul_of_mem _ (Subtype.property _), h]
  have h := hw _ hφ
  simp_rw [hq] at h
  rw [integral_indicator_const _ hA, integral_indicator_const _ hs, Complex.real_smul,
    Complex.real_smul, mul_one, mul_one] at h
  rw [measureReal_def, he]
  exact Complex.ofReal_injective h

/-- Finite positive mass on each member of the exhaustion rules out infinite quotient mass
there, even when only a complex Bochner integral identity is assumed. -/
theorem eq_sliceMeasure_of_weil (hB : MeasurableSet B) (hν : ∀ y : G, ν {t : M | y * t.val ∈ B} = 1)
    (hw : ∀ φ : G → ℂ, Integrable φ μ → (∫ x, φ x ∂μ) = ∫ q, ∫ t, φ (q.out * t.val) ∂ν ∂ρ)
    (S : ℕ → Set (G ⧸ M)) (hm : ∀ n, MeasurableSet (S n))
    (hp : ∀ n, 0 < sliceMeasure μ M B (S n)) (hf : ∀ n, sliceMeasure μ M B (S n) < ∞)
    (hu : ⋃ n, S n = Set.univ) : ρ = sliceMeasure μ M B := by
  apply Measure.ext_of_iUnion_eq_univ hu
  intro n
  have hfin : ρ (S n) ≠ ∞ := by
    intro h
    have he := measureReal_sliceMeasure hB hν hw (hm n) (hf n)
    rw [measureReal_def, measureReal_def, h, ENNReal.toReal_top] at he
    exact (ENNReal.toReal_pos (hp n).ne' (hf n).ne).ne' he
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hf' := (measure_mono (Set.inter_subset_right (s := s))).trans_lt (hf n)
  have hρ := (measure_mono (Set.inter_subset_right (s := s))).trans_lt (lt_top_iff_ne_top.mpr hfin)
  rw [← ofReal_measureReal hρ.ne, ← ofReal_measureReal hf'.ne,
    measureReal_sliceMeasure hB hν hw (hs.inter (hm n)) hf']

end Slice

namespace SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- Difference of the two heights of the inverse representative. -/
def quotientWidth (q : Q) : ℝ := heightLower F q.out⁻¹ - heightUpper F q.out⁻¹

theorem quotientWidth_mk (x : G) :
    quotientWidth (QuotientGroup.mk x) = heightLower F x⁻¹ - heightUpper F x⁻¹ := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (diagonal F) x
  rw [quotientWidth, ha, _root_.mul_inv_rev]
  exact height_difference_diagonal _ a⁻¹

theorem continuous_quotientWidth : Continuous (quotientWidth (F := F)) := by
  have hc : Continuous (fun x : G => rowNorm F x 1) := by unfold rowNorm; fun_prop
  have hu : Continuous (heightUpper F) := (hc.log (fun x => (rowNorm_pos x 1).ne')).neg
  rw [← (QuotientGroup.isOpenQuotientMap_mk (N := diagonal F)).continuous_comp_iff]
  simp only [Function.comp_def, quotientWidth_mk]
  exact (continuous_heightLower.sub hu).comp continuous_inv

theorem iUnion_quotientWidth : ⋃ n : ℕ, {q : Q | quotientWidth q ≤ n} = Set.univ := by
  exact Set.eq_univ_of_forall fun q => Set.mem_iUnion.mpr (exists_nat_ge (quotientWidth q))

variable [IsUltrametricDist F]

theorem quotientWidth_nonneg (q : Q) : 0 ≤ quotientWidth q :=
  sub_nonneg.mpr (heightUpper_le_heightLower _)

/-- On the slice the quotient width is exactly the log of the Cartan radius. -/
theorem exp_quotientWidth_of_mem {x : G} (hx : x ∈ heightSlice F) :
    Real.exp (quotientWidth (QuotientGroup.mk x)) = cartanRadius x := by
  have h := quotientWidth_nonneg (QuotientGroup.mk x)
  change heightLower F x⁻¹ = 0 at hx
  have h0 : rowNorm F x⁻¹ 0 = 1 := by
    rw [← Real.exp_log (rowNorm_pos x⁻¹ 0), ← heightLower, hx, Real.exp_zero]
  rw [← cartanRadius_inv, cartanRadius, h0, max_eq_right]
  · rw [quotientWidth_mk, hx, heightUpper, zero_sub, neg_neg, Real.exp_log (rowNorm_pos _ _)]
  · rw [quotientWidth_mk, hx, heightUpper, zero_sub, neg_neg] at h
    exact (Real.log_nonneg_iff (rowNorm_pos _ _)).mp h

variable [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]

omit [LocallyCompactSpace F] [IsUltrametricDist F] in
theorem measurableSet_quotientWidth_le (r : ℝ) : MeasurableSet {q : Q | quotientWidth q ≤ r} := by
  have : OpensMeasurableSpace Q := opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
    (hs.preimage QuotientGroup.continuous_mk).measurableSet
  exact (isClosed_le continuous_quotientWidth continuous_const).measurableSet

/-- Finite and strictly positive slice mass for each nonnegative width bound. -/
theorem sliceMeasure_quotientWidth {r : ℝ} (hr : 0 ≤ r) :
    let m := sliceMeasure dg (diagonal F) (heightSlice F) {q | quotientWidth q ≤ r}
    0 < m ∧ m < ∞ := by
  dsimp only [sliceMeasure]
  rw [Measure.map_apply QuotientGroup.measurable_coe (measurableSet_quotientWidth_le r),
    Measure.restrict_apply ((measurableSet_quotientWidth_le r).preimage QuotientGroup.measurable_coe)]
  constructor
  · have ho : IsOpen (integral F : Set G) := by
      rw [← truncationSet_zero]; exact (isClopen_truncationSet 0).isOpen
    refine lt_of_lt_of_le (ho.measure_pos dg ⟨1, (integral F).one_mem⟩) (measure_mono ?_)
    intro x hx
    have hu (i : Fin 2) : rowNorm F x⁻¹ i = 1 := by
      have he := rowNorm_mul (1 : G) ((integral F).inv_mem hx) i
      rw [one_mul] at he
      rw [he]
      fin_cases i <;> simp [rowNorm]
    have hB : x ∈ heightSlice F := by simp [heightSlice, heightLower, hu]
    refine ⟨?_, hB⟩
    change quotientWidth (QuotientGroup.mk x) ≤ r
    simpa [quotientWidth_mk, heightLower, heightUpper, hu] using hr
  · refine lt_of_le_of_lt (measure_mono ?_) (isCompact_truncationSet r).measure_lt_top
    rintro x ⟨h, hx⟩
    rw [mem_truncationSet_iff_radius, ← exp_quotientWidth_of_mem hx, abs_of_nonneg hr]
    exact Real.exp_le_exp.mpr h

theorem sigmaFinite_sliceMeasure : SigmaFinite (sliceMeasure dg (diagonal F) (heightSlice F)) :=
  ⟨⟨⟨fun n => {q | quotientWidth q ≤ (n : ℝ)}, fun _ => Set.mem_univ _,
    fun n => (sliceMeasure_quotientWidth dg (Nat.cast_nonneg n)).2, iUnion_quotientWidth⟩⟩⟩

variable (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))

theorem eq_sliceMeasure (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) (hw : IsWeilQuotient F dg dt dq) :
    dq = sliceMeasure dg (diagonal F) (heightSlice F) := by
  have := secondCountable_group (F := F)
  have := invInvariant_diagonal dt
  refine eq_sliceMeasure_of_weil measurableSet_heightSlice ?_ hw
    (fun n => {q | quotientWidth q ≤ (n : ℝ)}) (fun _ => measurableSet_quotientWidth_le _)
    (fun n => (sliceMeasure_quotientWidth dg (Nat.cast_nonneg n)).1)
    (fun n => (sliceMeasure_quotientWidth dg (Nat.cast_nonneg n)).2) iUnion_quotientWidth
  intro y
  rw [← Measure.measure_inv]
  exact measure_heightSlice_fiber dt ht y

theorem sigmaFinite_of_weil (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hw : IsWeilQuotient F dg dt dq) : SigmaFinite dq := by
  rw [eq_sliceMeasure dg dt dq ht hw]
  exact sigmaFinite_sliceMeasure dg

end SLTwo

end Langlands.TraceFormula.Ordinary.LocalTrace
