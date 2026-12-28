import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoCartan

/-! # The Cartan cutoff on translated diagonal tori -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

local notation "G" => SpecialLinearGroup (Fin 2) F

omit [IsUltrametricDist F] in
theorem rowNorm_pos (x : G) (i : Fin 2) : 0 < rowNorm F x i := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
  rw [norm_le_zero_iff] at h₁ h₂
  have hd := x.property
  rw [det_fin_two] at hd
  fin_cases i <;> simp_all

/-- The summand of an entry of `x⁻¹ t y` indexed by the `k`-th diagonal entry of `t`. -/
def torusSummand (x y : G) (t : diagonal F) (k i j : Fin 2) : F :=
  (x⁻¹).val i k * t.val.val k k * y.val k j

omit [IsUltrametricDist F] in
theorem torus_entry (x y : G) (t : diagonal F) (i j : Fin 2) :
    (x⁻¹ * t.val * y).val i j = torusSummand x y t 0 i j + torusSummand x y t 1 i j := by
  simp only [torusSummand, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    t.property.1, t.property.2, mul_zero, add_zero, zero_add]

omit [IsUltrametricDist F] in
private theorem summand_bound (x y : G) (t : diagonal F) (k : Fin 2) (r : ℝ) :
    (∀ i j, ‖torusSummand x y t k i j‖ ≤ r) ↔
      rowNorm F x (1 - k) * ‖t.val.val k k‖ * rowNorm F y k ≤ r := by
  have h : max ‖(x⁻¹).val 0 k‖ ‖(x⁻¹).val 1 k‖ = rowNorm F x (1 - k) := by
    fin_cases k <;> simp [rowNorm, SpecialLinearGroup.coe_inv, adjugate_fin_two, max_comm]
  rw [← h, rowNorm, max_mul_of_nonneg _ _ (norm_nonneg _),
    max_mul_of_nonneg _ _ ((norm_nonneg _).trans (le_max_left _ _)),
    mul_max_of_nonneg _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_max_of_nonneg _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [Fin.forall_fin_two, torusSummand, norm_mul, max_le_iff]

omit [IsUltrametricDist F] in
private theorem bounds (x y : G) (t : diagonal F) (r : ℝ) :
    ((∀ i j, ‖torusSummand x y t 0 i j‖ ≤ Real.exp r) ↔
      height F t - heightUpper F x + heightLower F y ≤ r) ∧
    ((∀ i j, ‖torusSummand x y t 1 i j‖ ≤ Real.exp r) ↔
      -height F t + heightLower F x - heightUpper F y ≤ r) := by
  have hd : t.val.val 0 0 * t.val.val 1 1 = 1 := by
    have hdet := t.val.property
    rw [det_fin_two] at hdet
    simpa [t.property.1] using hdet
  have h₀ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one hd)
  have h₁ := norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one hd)
  rw [summand_bound, summand_bound]
  simp only [sub_zero, sub_self, height, heightUpper, heightLower]
  rw [← Real.log_le_iff_le_exp (mul_pos (mul_pos (rowNorm_pos x 1) h₀) (rowNorm_pos y 0)),
    ← Real.log_le_iff_le_exp (mul_pos (mul_pos (rowNorm_pos x 0) h₁) (rowNorm_pos y 1))]
  simp only [Real.log_mul (mul_pos (rowNorm_pos x _) h₀).ne' (rowNorm_pos y _).ne',
    Real.log_mul (mul_pos (rowNorm_pos x _) h₁).ne' (rowNorm_pos y _).ne',
    Real.log_mul (rowNorm_pos x _).ne' h₀.ne', Real.log_mul (rowNorm_pos x _).ne' h₁.ne']
  rw [eq_inv_of_mul_eq_one_right hd, norm_inv, Real.log_inv]
  constructor <;> constructor <;> intro h <;> linarith

private theorem cancel_bound {a b : F} {r : ℝ} (h : ‖a + b‖ ≤ r) (ha : ‖a‖ ≤ r) :
    ‖b‖ ≤ r := by
  have hh := (IsUltrametricDist.norm_add_le_max (-a) (a + b)).trans
    (max_le (by simpa using ha) h)
  simpa using hh

private theorem bounds_iff_of_mem (x y : G) (t : diagonal F) {T r : ℝ} (hr : |T| ≤ r)
    (h : x⁻¹ * t.val * y ∈ (truncationData F).truncationSet T) :
    height F t - heightUpper F x + heightLower F y ≤ r ↔
      -height F t + heightLower F x - heightUpper F y ≤ r := by
  have hb (i j : Fin 2) := ((mem_truncationSet_iff_entries _ _).mp h i j).trans
    (Real.exp_le_exp.mpr hr)
  simp only [torus_entry] at hb
  rw [← (bounds x y t r).1, ← (bounds x y t r).2]
  exact ⟨fun ha i j => cancel_bound (hb i j) (ha i j),
    fun ha i j => cancel_bound (by rw [add_comm]; exact hb i j) (ha i j)⟩

/-- If the two truncation points are ordered, the torus cutoff is a closed interval. -/
theorem torus_mem_iff (x y : G) (t : diagonal F) {T : ℝ}
    (hT : pointLower F x y T ≤ pointUpper F x y T) :
    x⁻¹ * t.val * y ∈ (truncationData F).truncationSet T ↔
      pointLower F x y T ≤ height F t ∧ height F t ≤ pointUpper F x y T := by
  unfold pointLower pointUpper at *
  constructor
  · intro h
    have he := bounds_iff_of_mem x y t le_rfl h
    by_cases hu : height F t - heightUpper F x + heightLower F y ≤ |T|
    · have hl := he.mp hu
      constructor <;> linarith
    · have hl := mt he.mpr hu
      exfalso
      linarith
  · rintro ⟨hl, hu⟩
    rw [mem_truncationSet_iff_entries]
    intro i j
    rw [torus_entry]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((bounds x y t _).1.mpr (by linarith) i j) ((bounds x y t _).2.mpr (by linarith) i j))

/-- If the truncation points cross, cancellation can only occur on the middle slice. -/
theorem height_eq_midpoint_of_mem (x y : G) (t : diagonal F) {T : ℝ}
    (hT : pointUpper F x y T < pointLower F x y T)
    (h : x⁻¹ * t.val * y ∈ (truncationData F).truncationSet T) :
    2 * height F t = pointLower F x y T + pointUpper F x y T := by
  unfold pointLower pointUpper at *
  have he := bounds_iff_of_mem x y t le_rfl h
  have hu : |T| ≤ height F t - heightUpper F x + heightLower F y := by
    by_contra! hh
    have := he.mp hh.le
    linarith
  have hl : |T| ≤ -height F t + heightLower F x - heightUpper F y := by
    by_contra! hh
    have := he.mpr hh.le
    linarith
  have h₁ := (bounds_iff_of_mem x y t hu h).mp le_rfl
  have h₂ := (bounds_iff_of_mem x y t hl h).mpr le_rfl
  linarith

theorem truncation_eq_sigma (x y : G) (t : diagonal F) {T : ℝ}
    (hT : pointLower F x y T ≤ pointUpper F x y T) :
    (truncationData F).truncation T (x⁻¹ * t.val * y) =
      (sigma (pointLower F x y T) (pointUpper F x y T) (height F t) : ℂ) := by
  simp only [TruncationData.truncation_apply, torus_mem_iff x y t hT, sigma_of_le hT,
    apply_ite Int.cast, Int.cast_one, Int.cast_zero]

omit [IsUltrametricDist F] in
theorem eventually_points_ordered (x y : G) :
    ∀ᶠ T : ℝ in atTop, pointLower F x y T ≤ pointUpper F x y T := by
  filter_upwards [eventually_ge_atTop
    (heightLower F x - heightUpper F y - heightUpper F x + heightLower F y)] with T hT
  unfold pointLower pointUpper
  linarith [le_abs_self T, abs_nonneg T]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
