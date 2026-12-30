import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTorusCutoff
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWeightComparison
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalCharacters

/-! # Integration of the actual SL₂ cutoff along the split torus -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NormedField F]

local notation "G" => SpecialLinearGroup (Fin 2) F

private theorem entry_ne_zero (t : diagonal F) : t.val.val 0 0 ≠ 0 :=
  (diagonalEquiv.symm t).ne_zero

theorem height_mul (s t : diagonal F) : height F (s * t) = height F s + height F t := by
  change Real.log ‖(↑(diagonalEquiv.symm (s * t)) : F)‖ = _
  rw [map_mul, Units.val_mul, norm_mul, Real.log_mul (by simp) (by simp)]
  rfl

theorem height_mem (t : diagonal F) : height F t ∈ lattice F :=
  (mem_lattice_iff F _).mpr ⟨diagonalEquiv.symm t, rfl⟩

theorem continuous_height : Continuous (height F) := by
  unfold height
  apply Continuous.log (by fun_prop)
  exact fun t => norm_ne_zero_iff.mpr (entry_ne_zero t)

variable [IsUltrametricDist F]

/-- The set of diagonal elements retained by the translated Cartan cutoff. -/
def torusWindow (x y : G) (T : ℝ) : Set (diagonal F) :=
  {t | x⁻¹ * t.val * y ∈ (truncationData F).truncationSet T}

theorem torusCutoff_eq_indicator (x y : G) (T : ℝ) :
    (fun t : diagonal F => (truncationData F).truncation T (x⁻¹ * t.val * y)) =
      (torusWindow x y T).indicator (fun _ => (1 : ℂ)) := by
  funext t
  rw [TruncationData.truncation_apply]
  by_cases h : x⁻¹ * t.val * y ∈ (truncationData F).truncationSet T
  · rw [ite_eq_left h, Set.indicator_of_mem (show t ∈ torusWindow x y T from h)]
  · rw [ite_eq_right h, Set.indicator_of_notMem (show t ∉ torusWindow x y T from h)]

variable [MeasurableSpace (diagonal F)] [BorelSpace (diagonal F)]
  (dt : Measure (diagonal F)) [dt.IsMulLeftInvariant]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

omit [IsUltrametricDist F] in
include ht in
/-- Normalizing the units to mass one normalizes every height fiber. -/
theorem measure_height_eq (r : ℝ) (hr : r ∈ lattice F) :
    dt {t | height F t = r} = 1 := by
  obtain ⟨a, rfl⟩ := (mem_lattice_iff F r).mp hr
  rw [← measure_preimage_mul dt (diagUnit a)]
  refine Eq.trans (congrArg dt ?_) ht
  ext t
  change height F (diagUnit a * t) = Real.log ‖(a : F)‖ ↔ ‖t.val.val 0 0‖ = 1
  rw [height_mul, show height F (diagUnit a) = Real.log ‖(a : F)‖ from rfl,
    add_eq_left, height]
  exact ⟨fun h => by rw [← Real.exp_log (norm_pos_iff.mpr (entry_ne_zero t)), h, Real.exp_zero],
    fun h => by rw [h, Real.log_one]⟩

theorem measurableSet_torusWindow (x y : G) (T : ℝ) : MeasurableSet (torusWindow x y T) :=
  ((isClopen_truncationSet T).isClosed.preimage
    (show Continuous (fun t : diagonal F => x⁻¹ * t.val * y) by fun_prop)).measurableSet

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hΛ : lattice F = AddSubgroup.zmultiples ℓ)

omit [IsUltrametricDist F] [MeasurableSpace (diagonal F)] [BorelSpace (diagonal F)] in
include hΛ in
private theorem lattice_index (r : ℝ) (hr : r ∈ lattice F) : ∃ a : ℤ, (a : ℝ) * ℓ = r := by
  rw [hΛ] at hr
  simpa only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul] using hr

omit [IsUltrametricDist F] in
include hℓ hΛ ht in
/-- The mass of a closed height segment is the number of lattice points it contains. -/
theorem measure_height_segment (a b : ℤ) :
    dt {t | (a : ℝ) * ℓ ≤ height F t ∧ height F t ≤ (b : ℝ) * ℓ} =
      (Finset.Icc a b).card := by
  let f : ℤ → Set (diagonal F) := fun n => {t | height F t = (n : ℝ) * ℓ}
  have he : {t | (a : ℝ) * ℓ ≤ height F t ∧ height F t ≤ (b : ℝ) * ℓ} =
      ⋃ n ∈ Finset.Icc a b, f n := by
    ext t
    obtain ⟨k, hk⟩ := lattice_index hΛ _ (height_mem t)
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, f, ← hk, Finset.mem_Icc,
      mul_le_mul_iff_left₀ hℓ, mul_left_inj' hℓ.ne', Int.cast_le, Int.cast_inj]
    simp
  have hd : Set.PairwiseDisjoint (↑(Finset.Icc a b)) f := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun t hi hj => hij ?_
    have h : (i : ℝ) * ℓ = (j : ℝ) * ℓ := Eq.trans (Eq.symm hi) hj
    exact_mod_cast mul_right_cancel₀ hℓ.ne' h
  have hm (n : ℤ) : MeasurableSet (f n) :=
    (isClosed_eq continuous_height continuous_const).measurableSet
  have hv (n : ℤ) : dt (f n) = 1 := by
    apply measure_height_eq dt ht
    rw [hΛ, AddSubgroup.mem_zmultiples_iff]
    exact ⟨n, by rw [zsmul_eq_mul]⟩
  rw [he, measure_biUnion_finset hd (fun n _ => hm n)]
  simp [hv]

include ht hℓ hΛ in
/-- On the ordered region, the true torus integral is the signed lattice weight. -/
theorem integral_torusCutoff_eq (x y : G) (T : lattice F)
    (ho : pointLower F x y T ≤ pointUpper F x y T) :
    Integrable (fun t : diagonal F => (truncationData F).truncation T (x⁻¹ * t.val * y)) dt ∧
    (∫ t : diagonal F, (truncationData F).truncation T (x⁻¹ * t.val * y) ∂dt) =
      truncatedWeight F x y T := by
  have hT : |(T : ℝ)| ∈ lattice F := by
    rcases le_total 0 (T : ℝ) with h | h
    · rw [abs_of_nonneg h]; exact T.property
    · rw [abs_of_nonpos h]; exact (lattice F).neg_mem T.property
  obtain ⟨a, ha⟩ := lattice_index hΛ (pointLower F x y T)
    ((lattice F).sub_mem ((lattice F).add_mem ((lattice F).neg_mem hT) (heightLower_mem x))
      (heightUpper_mem y))
  obtain ⟨b, hb⟩ := lattice_index hΛ (pointUpper F x y T)
    ((lattice F).sub_mem ((lattice F).add_mem hT (heightUpper_mem x)) (heightLower_mem y))
  have hab : a ≤ b := by
    have h := ha.le.trans (ho.trans hb.ge)
    exact_mod_cast (mul_le_mul_iff_left₀ hℓ).mp h
  have hw : dt (torusWindow x y T) = (Finset.Icc a b).card := by
    rw [← measure_height_segment dt ht hℓ hΛ a b, ha, hb]
    exact congrArg dt (Set.ext fun t => torus_mem_iff x y t ho)
  rw [torusCutoff_eq_indicator, integral_indicator_const _ (measurableSet_torusWindow x y T),
    Measure.real, hw, truncatedWeight, ← ha, ← hb, sigma_lattice_sum hℓ hΛ]
  constructor
  · rw [integrable_indicator_iff (measurableSet_torusWindow x y T)]
    exact integrableOn_const (by rw [hw]; finiteness)
  · rw [ENNReal.toReal_natCast, Complex.real_smul, mul_one, Complex.ofReal_natCast,
      Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring

include ht in
/-- When the points cross, the window lies in at most one unit coset. -/
theorem measure_torusWindow_le_one (x y : G) (T : ℝ)
    (ho : pointUpper F x y T < pointLower F x y T) : dt (torusWindow x y T) ≤ 1 := by
  rcases (torusWindow x y T).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · simp [h]
  rw [← measure_height_eq dt ht _ (height_mem s)]
  apply measure_mono
  intro t ht'
  change height F t = height F s
  linarith [height_eq_midpoint_of_mem x y s ho hs, height_eq_midpoint_of_mem x y t ho ht']

include ht hℓ hΛ in
theorem integral_torusCutoff_hasConstantTerm (x y : G) :
    HasConstantTerm (lattice F) (regionFilter (lattice F) root 1)
      (fun T => ∫ t : diagonal F, (truncationData F).truncation T (x⁻¹ * t.val * y) ∂dt)
      (1 - volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume) x y) := by
  obtain ⟨E, he, hc⟩ := truncatedWeight_hasConstantTerm hℓ hΛ x y
  refine ⟨E, he.congr' ?_, hc⟩
  have hn : Tendsto (fun T : lattice F => ‖(T : ℝ)‖) (regionFilter (lattice F) root 1) atTop :=
    tendsto_comap.mono_left inf_le_left
  filter_upwards [hn.eventually (eventually_points_ordered x y)] with T hT
  have ho : pointLower F x y T ≤ pointUpper F x y T := by
    simpa only [pointLower, pointUpper, Real.norm_eq_abs, abs_abs] using hT
  rw [(integral_torusCutoff_eq dt ht hℓ hΛ x y T ho).2]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
