import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWidthVolume

/-! # An upper bound for the Haar measure of Cartan balls -/

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] (π : Uniformizer F)
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- The group Cartan ball at an integral multiple of the lattice step. -/
def cartanBall (n : ℕ) : Set G := (SLTwo.truncationData F).truncationSet ((n : ℝ) * π.step)

theorem mem_cartanBall (n : ℕ) (y : G) :
    y ∈ π.cartanBall n ↔ cartanRadius y ≤ (‖(π.val : F)‖ ^ n)⁻¹ := by
  rw [cartanBall, mem_truncationSet_iff_radius, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) π.step_pos.le),
    step, mul_neg, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos (norm_pos_iff.mpr π.val.ne_zero) _)]

theorem isCompact_cartanBall [LocallyCompactSpace F] (n : ℕ) : IsCompact (π.cartanBall n) :=
  isCompact_truncationSet _

private theorem bounds {n : ℕ} {y : G} (hy : y ∈ π.cartanBall n) :
    -(n * π.step) ≤ heightLower F y⁻¹ ∧ heightLower F y⁻¹ ≤ n * π.step ∧
      quotientWidth (QuotientGroup.mk y) ≤ 2 * (n * π.step) := by
  have hb := (mem_truncationSet_iff_radius _ _).mp hy
  rw [← cartanRadius_inv, cartanRadius, max_le_iff, abs_of_nonneg
    (mul_nonneg (Nat.cast_nonneg n) π.step_pos.le)] at hb
  have h0 : heightLower F y⁻¹ ≤ n * π.step := by
    rw [heightLower, ← Real.exp_le_exp, Real.exp_log (rowNorm_pos _ _)]
    exact hb.1
  have h1 : -(n * π.step) ≤ heightUpper F y⁻¹ := by
    rw [heightUpper, neg_le_neg_iff, ← Real.exp_le_exp, Real.exp_log (rowNorm_pos _ _)]
    exact hb.2
  rw [quotientWidth_mk]
  exact ⟨h1.trans (heightUpper_le_heightLower _), h0, by linarith⟩

/-- At most `2n+1` right translates of the slice with width at most `2n` lattice
steps suffice to cover the ball. -/
theorem cartanBall_subset (n : ℕ) :
    π.cartanBall n ⊆ ⋃ k ∈ Finset.Icc (-(n : ℤ)) n,
      (fun y : G => y * (diagUnit (π.val ^ k)).val⁻¹) ⁻¹'
        ((QuotientGroup.mk ⁻¹' {q : Q | quotientWidth q ≤ 2 * (n * π.step)}) ∩ heightSlice F) := by
  intro y hy
  obtain ⟨hl, hu, hw⟩ := π.bounds hy
  have hm := heightLower_mem y⁻¹
  rw [π.generates, AddSubgroup.mem_zmultiples_iff] at hm
  obtain ⟨k, hk⟩ := hm
  rw [zsmul_eq_mul] at hk
  have hk' : (k : ℝ) * π.step = heightLower F y⁻¹ := hk
  rw [← hk', ← neg_mul, mul_le_mul_iff_left₀ π.step_pos] at hl
  rw [← hk', mul_le_mul_iff_left₀ π.step_pos] at hu
  refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr
    ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩, ?_⟩⟩
  let t := diagUnit (π.val ^ k)
  constructor
  · change quotientWidth (QuotientGroup.mk (y * t.val⁻¹)) ≤ _
    rwa [QuotientGroup.mk_mul_of_mem _ ((diagonal F).inv_mem t.property)]
  · change heightLower F (y * t.val⁻¹)⁻¹ = 0
    have he : height F t = -(k : ℝ) * π.step := by
      change Real.log ‖(↑(π.val ^ k) : F)‖ = _
      rw [π.log_norm, π.ord_zpow]
    rw [_root_.mul_inv_rev, inv_inv, heightLower_diagonal, he, neg_mul, hk', neg_add_cancel]

variable [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]

/-- The width volume estimate on the slice yields a bound with a linear factor. -/
theorem measure_cartanBall_le (n : ℕ) :
    dg (π.cartanBall n) ≤ (2 * (n : ℝ≥0∞) + 1) *
      (dg (integral F) * ENNReal.ofReal (normalizedAbs F (((π.val : F)^n)⁻¹ ^ 2))) := by
  have := rightInvariant_group dg
  let a := ((π.val : F)^n)⁻¹ ^ 2
  have ha : 1 ≤ ‖a‖ := by
    unfold a
    rw [norm_pow, norm_inv, norm_pow]
    apply one_le_pow₀
    exact one_le_inv_iff₀.mpr ⟨pow_pos (norm_pos_iff.mpr π.val.ne_zero) _,
      pow_le_one₀ (norm_nonneg _) π.lt_one.le⟩
  have e : Real.log ‖a‖ = 2 * (n * π.step) := by
    unfold a
    rw [norm_pow, norm_inv, norm_pow, Real.log_pow, Real.log_inv, Real.log_pow, step]
    push_cast
    ring
  have hm := sliceMeasure_width_volume dg ha
  unfold sliceMeasure at hm
  rw [e, Measure.map_apply QuotientGroup.measurable_coe (measurableSet_quotientWidth_le _),
    Measure.restrict_apply ((measurableSet_quotientWidth_le _).preimage QuotientGroup.measurable_coe)] at hm
  apply le_trans (measure_mono (π.cartanBall_subset n))
  apply le_trans (measure_biUnion_finset_le _ _)
  have hcard : (Finset.Icc (-(n : ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
  simp only [measure_preimage_mul_right, hm, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  exact le_rfl

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
