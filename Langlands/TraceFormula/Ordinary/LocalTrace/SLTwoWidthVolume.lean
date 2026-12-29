import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoQuotientMeasure
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSplitMeasurable

/-! # Volume of a width ball on the diagonal quotient of SL₂ -/

noncomputable section

open Matrix MeasureTheory Metric
open scoped ENNReal Pointwise

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- Lower triangular root group coordinate. -/
def lowerShear (u : F) : G := ⟨!![1, 0; u, 1], by simp [det_fin_two]⟩

theorem lowerShear_add (u v : F) : lowerShear (u + v) = lowerShear u * lowerShear v := by
  ext i j
  change _ = ((lowerShear u).val * (lowerShear v).val) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [lowerShear]

@[simp] theorem lowerShear_neg (u : F) : lowerShear (-u) = (lowerShear u)⁻¹ := by
  ext i j
  change _ = (lowerShear u).val.adjugate i j
  rw [adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [lowerShear]

theorem continuous_lowerShear : Continuous (lowerShear (F := F)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem cartanRadius_lowerShear (u : F) : cartanRadius (lowerShear u) = max ‖u‖ 1 := by
  simp [cartanRadius, rowNorm, lowerShear]

variable [IsUltrametricDist F]

theorem lowerShear_mem_integral (u : F) : lowerShear u ∈ integral F ↔ ‖u‖ ≤ 1 := by
  change (∀ i j, ‖(lowerShear u).val i j‖ ≤ 1) ↔ _
  rw [← cartanRadius_le_iff, cartanRadius_lowerShear, max_le_iff, and_iff_left le_rfl]

/-- A matrix lies in the slice iff a lower shear on the right makes it integral. -/
theorem mem_heightSlice_iff_shear (x : G) :
    x ∈ heightSlice F ↔ ∃ u : F, x * lowerShear u ∈ integral F := by
  constructor
  · intro hx
    change heightLower F x⁻¹ = 0 at hx
    have h : max ‖x.val 1 1‖ ‖x.val 0 1‖ = 1 := by
      have e := Real.exp_log (rowNorm_pos x⁻¹ 0)
      rw [← heightLower, hx, Real.exp_zero] at e
      simpa [rowNorm, adjugate_fin_two] using e.symm
    obtain ⟨hd, hb⟩ := max_le_iff.mp h.le
    have hdet := x.property
    rw [det_fin_two] at hdet
    rcases max_choice ‖x.val 1 1‖ ‖x.val 0 1‖ with he | he
    · have h1 := he.symm.trans h
      have hn : x.val 1 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; norm_num)
      have h0 : x.val 0 0 + x.val 0 1 * (-x.val 1 0 / x.val 1 1) = (x.val 1 1)⁻¹ := by
        field_simp
        linear_combination hdet
      have hz : x.val 1 0 + x.val 1 1 * (-x.val 1 0 / x.val 1 1) = 0 := by field_simp; ring
      refine ⟨-x.val 1 0 / x.val 1 1, fun i j => ?_⟩
      change ‖(x.val * (lowerShear (-x.val 1 0 / x.val 1 1)).val) i j‖ ≤ 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [lowerShear, h0, hz, h1, hb]
    · have h1 := he.symm.trans h
      have hn : x.val 0 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; norm_num)
      have h0 : x.val 1 0 + x.val 1 1 * (-x.val 0 0 / x.val 0 1) = -(x.val 0 1)⁻¹ := by
        field_simp
        linear_combination -hdet
      have hz : x.val 0 0 + x.val 0 1 * (-x.val 0 0 / x.val 0 1) = 0 := by field_simp; ring
      refine ⟨-x.val 0 0 / x.val 0 1, fun i j => ?_⟩
      change ‖(x.val * (lowerShear (-x.val 0 0 / x.val 0 1)).val) i j‖ ≤ 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [lowerShear, h0, hz, h1, hd]
  · rintro ⟨u, hu⟩
    have e := rowNorm_mul (lowerShear u) ((integral F).inv_mem hu) 0
    rw [_root_.mul_inv_rev, mul_inv_cancel_left] at e
    change Real.log (rowNorm F x⁻¹ 0) = 0
    rw [e]
    simp [rowNorm, lowerShear]

theorem radius_of_shear_mem {x : G} {u : F} (hu : x * lowerShear u ∈ integral F) :
    cartanRadius x = max ‖u‖ 1 := by
  have h := cartanRadius_mul_left (lowerShear u)⁻¹ hu
  rwa [mul_inv_cancel_right, cartanRadius_inv, cartanRadius_lowerShear] at h

theorem shear_fiber {x : G} {u : F} (hu : x * lowerShear u ∈ integral F) (v : F) :
    x * lowerShear v ∈ integral F ↔ ‖v - u‖ ≤ 1 := by
  rw [← lowerShear_mem_integral]
  conv_rhs => rw [← (integral F).mul_mem_cancel_left hu, mul_assoc, ← lowerShear_add,
    add_sub_cancel]

private theorem shear_section [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (x : G) {R : ℝ} (hr : 1 ≤ R) :
    μ {v : F | x * lowerShear v ∈ integral F ∧ ‖v‖ ≤ R} =
    ({y : G | quotientWidth (QuotientGroup.mk y) ≤ Real.log R} ∩ heightSlice F).indicator
      (fun _ => μ (closedBall (0 : F) 1)) x := by
  have h (v : F) (hv : x * lowerShear v ∈ integral F) :
      quotientWidth (QuotientGroup.mk x) ≤ Real.log R ↔ ‖v‖ ≤ R := by
    rw [← Real.exp_le_exp, Real.exp_log (lt_of_lt_of_le one_pos hr),
      exp_quotientWidth_of_mem ((mem_heightSlice_iff_shear x).mpr ⟨v,hv⟩),
      radius_of_shear_mem hv, max_le_iff, and_iff_left hr]
  by_cases hx : x ∈ {y : G | quotientWidth (QuotientGroup.mk y) ≤ Real.log R} ∩ heightSlice F
  · rw [Set.indicator_of_mem hx]
    obtain ⟨u, hu⟩ := (mem_heightSlice_iff_shear x).mp hx.2
    rw [← measure_preimage_add_right μ (-u) (closedBall (0 : F) 1)]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_closedBall, dist_zero_right,
      ← sub_eq_add_neg]
    exact ⟨fun hv => (shear_fiber hu v).mp hv.1,
      fun hv => ⟨(shear_fiber hu v).mpr hv, (h v ((shear_fiber hu v).mpr hv)).mp hx.1⟩⟩
  · rw [Set.indicator_of_notMem hx, ← measure_empty (μ := μ)]
    congr 1
    exact Set.eq_empty_of_forall_notMem fun v hv =>
      hx ⟨(h v hv.1).mpr hv.2, (mem_heightSlice_iff_shear x).mpr ⟨v,hv.1⟩⟩

variable [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]

private theorem width_volume_mul [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {R : ℝ} (hr : 1 ≤ R) :
    μ (closedBall (0 : F) 1) *
      sliceMeasure dg (diagonal F) (heightSlice F) {q | quotientWidth q ≤ Real.log R} =
    dg (integral F) * μ (closedBall (0 : F) R) := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := rightInvariant_group dg
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let S := {z : G × F | z.1 * lowerShear z.2 ∈ integral F ∧ ‖z.2‖ ≤ R}
  have hS : MeasurableSet S := by
    have hK : MeasurableSet (integral F : Set G) := isCompact_integral.measurableSet
    exact (hK.preimage (continuous_fst.mul (continuous_lowerShear.comp continuous_snd)).measurable).inter
      (measurableSet_le measurable_snd.norm measurable_const)
  have hq := (measurableSet_quotientWidth_le (F := F) (Real.log R)).preimage
    QuotientGroup.measurable_coe
  unfold sliceMeasure
  rw [Measure.map_apply QuotientGroup.measurable_coe (measurableSet_quotientWidth_le _),
    Measure.restrict_apply hq]
  trans (dg.prod μ) S
  · rw [Measure.prod_apply hS, ← setLIntegral_const, ← lintegral_indicator (hq.inter measurableSet_heightSlice)]
    exact lintegral_congr fun x => (shear_section μ x hr).symm
  · rw [Measure.prod_apply_symm hS, ← setLIntegral_const, ← lintegral_indicator measurableSet_closedBall]
    apply lintegral_congr
    intro v
    by_cases hv : ‖v‖ ≤ R
    · rw [Set.indicator_of_mem (show v ∈ closedBall (0 : F) R by simpa using hv)]
      simp only [S, Set.preimage_ofPred_eq, and_iff_left hv]
      exact measure_preimage_mul_right dg (lowerShear v) (integral F)
    · simp [S, hv, Set.indicator_of_notMem]

/-- Exact mass of a width ball in the slice normalization. -/
theorem sliceMeasure_width_volume {a : F} (ha : 1 ≤ ‖a‖) :
    sliceMeasure dg (diagonal F) (heightSlice F) {q | quotientWidth q ≤ Real.log ‖a‖} =
    dg (integral F) * ENNReal.ofReal (normalizedAbs F a) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let μ : Measure F := Measure.addHaar
  have ha' := norm_pos_iff.mp (lt_of_lt_of_le one_pos ha)
  have hp : μ (closedBall (0 : F) 1) ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds μ (closedBall_mem_nhds (0 : F) one_pos)).ne'
  have hf : μ (closedBall (0 : F) 1) ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  apply (ENNReal.mul_right_inj hp hf).mp
  rw [width_volume_mul dg μ ha, normalizedAbs, dite_eq_right ha', ENNReal.ofReal_coe_nnreal,
    mul_left_comm, mul_comm (μ _), distribHaarChar_mul]
  change _ = dg _ * μ (a • closedBall (0 : F) 1)
  rw [smul_unitClosedBall]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
