import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTorusIntegral

/-! # The remainder after replacing the torus cutoff by its signed lattice weight -/

noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hΛ : lattice F = AddSubgroup.zmultiples ℓ)

include hℓ hΛ in
/-- Reversed lattice endpoints are at least one step apart. -/
theorem point_gap (x y : G) (T : lattice F) (ho : pointUpper F x y T < pointLower F x y T) :
    1 ≤ volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume) x y - (2 / ℓ) * |(T : ℝ)| := by
  have hT : |(T : ℝ)| ∈ lattice F := by
    rcases le_total 0 (T : ℝ) with h | h
    · rw [abs_of_nonneg h]; exact T.property
    · rw [abs_of_nonpos h]; exact (lattice F).neg_mem T.property
  have hg : pointLower F x y T - pointUpper F x y T ∈ lattice F :=
    (lattice F).sub_mem
      ((lattice F).sub_mem ((lattice F).add_mem ((lattice F).neg_mem hT) (heightLower_mem x))
        (heightUpper_mem y))
      ((lattice F).sub_mem ((lattice F).add_mem hT (heightUpper_mem x)) (heightLower_mem y))
  simp only [hΛ, AddSubgroup.mem_zmultiples_iff] at hg
  obtain ⟨n, hn⟩ := hg
  rw [zsmul_eq_mul] at hn
  have hp : (0 : ℝ) < n := pos_of_mul_pos_left (hn.trans_gt (sub_pos.mpr ho)) hℓ.le
  have hn₁ : (1 : ℝ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast hp
    exact_mod_cast Int.add_one_le_of_lt this
  rw [volumeWeight_smul_volume (inv_nonneg.mpr hℓ.le)]
  convert hn₁ using 1
  unfold pointLower pointUpper at hn
  field_simp
  linarith

variable [MeasurableSpace (diagonal F)] [BorelSpace (diagonal F)]
  (dt : Measure (diagonal F)) [dt.IsMulLeftInvariant]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

include ht hℓ hΛ in
/-- The cutoff along a translated torus is integrable for every lattice parameter. -/
theorem integrable_torusCutoff (x y : G) (T : lattice F) :
    Integrable (fun t : diagonal F => (truncationData F).truncation T (x⁻¹ * t.val * y)) dt := by
  rcases le_or_gt (pointLower F x y T) (pointUpper F x y T) with ho | ho
  · exact (integral_torusCutoff_eq dt ht hℓ hΛ x y T ho).1
  rw [torusCutoff_eq_indicator, integrable_indicator_iff (measurableSet_torusWindow x y T)]
  exact integrableOn_const
    ((measure_torusWindow_le_one dt ht x y T ho).trans_lt ENNReal.one_lt_top).ne

/-- Excess of the actual window mass over the affine expression for the signed weight. -/
def torusError (ℓ : ℝ) (x y : G) (T : lattice F) : ℝ :=
  dt.real (torusWindow x y T) - ((2 / ℓ) * |(T : ℝ)| +
    (1 - volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume) x y))

include ht hℓ hΛ in
theorem torusError_eq_zero (x y : G) (T : lattice F)
    (ho : pointLower F x y T ≤ pointUpper F x y T) : torusError dt ℓ x y T = 0 := by
  have h := (integral_torusCutoff_eq dt ht hℓ hΛ x y T ho).2
  rw [torusCutoff_eq_indicator, integral_indicator_const _ (measurableSet_torusWindow x y T),
    Complex.real_smul, mul_one, truncatedWeight_eq hℓ hΛ] at h
  apply sub_eq_zero.mpr
  exact_mod_cast h

include ht hℓ hΛ in
/-- The error is nonnegative and bounded by the positive part of the reversed gap. -/
theorem torusError_bounds (x y : G) (T : lattice F) :
    0 ≤ torusError dt ℓ x y T ∧ torusError dt ℓ x y T ≤
      max (volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume) x y - (2 / ℓ) * |(T : ℝ)|) 0 := by
  rcases le_or_gt (pointLower F x y T) (pointUpper F x y T) with ho | ho
  · rw [torusError_eq_zero hℓ hΛ dt ht x y T ho]
    exact ⟨le_rfl, le_max_right ..⟩
  have hm : dt.real (torusWindow x y T) ≤ 1 := by
    simpa only [Measure.real, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (measure_torusWindow_le_one dt ht x y T ho)
  unfold torusError
  constructor
  · linarith [point_gap hℓ hΛ x y T ho, measureReal_nonneg (μ := dt) (s := torusWindow x y T)]
  · exact le_max_of_le_left (by linarith)

include ht hℓ hΛ in
theorem torusError_le_volumeWeight (x y : G) (T : lattice F) :
    torusError dt ℓ x y T ≤ volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume) x y := by
  refine (torusError_bounds hℓ hΛ dt ht x y T).2.trans (max_le ?_ ?_)
  · exact sub_le_self _ (by positivity)
  · exact ENNReal.toReal_nonneg

include ht hℓ hΛ in
theorem eventually_torusError_eq_zero (x y : G) :
    ∀ᶠ T in regionFilter (lattice F) root 1, torusError dt ℓ x y T = 0 := by
  have hn : Tendsto (fun T : lattice F => ‖(T : ℝ)‖) (regionFilter (lattice F) root 1) atTop :=
    tendsto_comap.mono_left inf_le_left
  filter_upwards [hn.eventually (eventually_points_ordered x y)] with T hT
  apply torusError_eq_zero hℓ hΛ dt ht
  simpa only [pointLower, pointUpper, Real.norm_eq_abs, abs_abs] using hT

omit [dt.IsMulLeftInvariant] in
/-- Exact decomposition on all lattice parameters, including crossed endpoints. -/
theorem integral_torusCutoff_decomposition (ℓ : ℝ) (x y : G) (T : lattice F) :
    (∫ t : diagonal F, (truncationData F).truncation T (x⁻¹ * t.val * y) ∂dt) =
      (2 / (ℓ : ℂ)) * |(T : ℝ)| + (1 - volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume) x y) +
        torusError dt ℓ x y T := by
  rw [torusCutoff_eq_indicator, integral_indicator_const _ (measurableSet_torusWindow x y T),
    Complex.real_smul, mul_one, torusError]
  push_cast
  ring

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
