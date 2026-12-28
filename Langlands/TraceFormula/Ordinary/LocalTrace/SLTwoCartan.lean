import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGeometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! # Cartan decomposition and the truncation sets of SL₂ -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Matrix.Norms.Elementwise

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

local notation "G" => SpecialLinearGroup (Fin 2) F

/-- Maximum absolute value of the entries of a matrix in SL₂. -/
def cartanRadius (x : G) : ℝ := max (rowNorm F x 0) (rowNorm F x 1)

omit [IsUltrametricDist F] in
theorem cartanRadius_le_iff (x : G) (r : ℝ) :
    cartanRadius x ≤ r ↔ ∀ i j, ‖x.val i j‖ ≤ r := by
  simp only [cartanRadius, rowNorm, max_le_iff, Fin.forall_fin_two]

omit [IsUltrametricDist F] in
theorem cartanRadius_inv (x : G) : cartanRadius x⁻¹ = cartanRadius x := by
  simp [cartanRadius, rowNorm, SpecialLinearGroup.coe_inv, adjugate_fin_two,
    max_comm, max_left_comm, max_assoc]

theorem cartanRadius_mul_right (x : G) {k : G} (hk : k ∈ integral F) :
    cartanRadius (x * k) = cartanRadius x := by
  rw [cartanRadius, rowNorm_mul x hk, rowNorm_mul x hk, cartanRadius]

theorem cartanRadius_mul_left (x : G) {k : G} (hk : k ∈ integral F) :
    cartanRadius (k * x) = cartanRadius x := by
  rw [← cartanRadius_inv, _root_.mul_inv_rev, cartanRadius_mul_right _ ((integral F).inv_mem hk),
    cartanRadius_inv]

private def rotation (F : Type*) [Field F] : SpecialLinearGroup (Fin 2) F :=
  ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

private theorem rotation_mem : rotation F ∈ integral F := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

private theorem pivot (x : G) :
    ∃ k₁ ∈ integral F, ∃ k₂ ∈ integral F, ‖(k₁ * x * k₂).val 0 0‖ = cartanRadius x := by
  have h : ∃ k ∈ integral F, rowNorm F (k * x) 0 = cartanRadius x := by
    unfold cartanRadius
    rcases max_choice (rowNorm F x 0) (rowNorm F x 1) with e | e
    · exact ⟨1, (integral F).one_mem, by rw [one_mul, e]⟩
    · refine ⟨rotation F, rotation_mem, ?_⟩
      rw [e]
      simp only [rowNorm, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [rotation]
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, ?_⟩
  rw [← e, rowNorm]
  rcases max_choice ‖(k * x).val 0 0‖ ‖(k * x).val 0 1‖ with h | h
  · exact ⟨1, (integral F).one_mem, by rw [mul_one, h]⟩
  · refine ⟨rotation F, rotation_mem, ?_⟩
    rw [h]
    rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [rotation]

private theorem clear_pivot (x : G) (hx : ‖x.val 0 0‖ = cartanRadius x) :
    ∃ u ∈ integral F, ∃ v ∈ integral F, u * x * v ∈ diagonal F := by
  have bound : ∀ i j, ‖x.val i j‖ ≤ ‖x.val 0 0‖ :=
    (cartanRadius_le_iff x _).mp hx.ge
  have ha : x.val 0 0 ≠ 0 := by
    intro h
    have hc := bound 1 0
    rw [h, norm_zero, norm_le_zero_iff] at hc
    have hdet := x.property
    rw [det_fin_two] at hdet
    simp [h, hc] at hdet
  have hs (i j : Fin 2) : ‖-x.val i j / x.val 0 0‖ ≤ 1 := by
    rw [norm_div, norm_neg, div_le_one (norm_pos_iff.mpr ha)]
    exact bound i j
  let u : G := ⟨!![1, 0; -x.val 1 0 / x.val 0 0, 1], by simp [det_fin_two]⟩
  let v : G := ⟨!![1, -x.val 0 1 / x.val 0 0; 0, 1], by simp [det_fin_two]⟩
  refine ⟨u, ?_, v, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [u]
    simpa using hs 1 0
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [v]
    simpa using hs 0 1
  · constructor <;>
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [u, v] <;>
      field_simp <;> ring

/-- Cartan decomposition obtained by pivoting at an entry of maximal norm. -/
theorem cartan (x : G) :
    ∃ k₁ ∈ integral F, ∃ k₂ ∈ integral F, ∃ m : diagonal F, x = k₁ * m.val * k₂ := by
  obtain ⟨k, hk, l, hl, h⟩ := pivot x
  have hp : ‖(k * x * l).val 0 0‖ = cartanRadius (k * x * l) := by
    rw [cartanRadius_mul_right _ hl, cartanRadius_mul_left _ hk, h]
  obtain ⟨u, hu, v, hv, e⟩ := clear_pivot _ hp
  refine ⟨(u * k)⁻¹, (integral F).inv_mem ((integral F).mul_mem hu hk),
    (l * v)⁻¹, (integral F).inv_mem ((integral F).mul_mem hl hv), ⟨_, e⟩, ?_⟩
  change x = (u * k)⁻¹ * (u * (k * x * l) * v) * (l * v)⁻¹
  group

omit [IsUltrametricDist F] in
theorem cartanRadius_diagonal (m : diagonal F) :
    cartanRadius m.val = Real.exp |height F m| := by
  have hd : m.val.val 0 0 * m.val.val 1 1 = 1 := by
    have hdet := m.val.property
    rw [det_fin_two] at hdet
    simpa [m.property.1] using hdet
  have ha := left_ne_zero_of_mul_eq_one hd
  have hb := eq_inv_of_mul_eq_one_right hd
  simp only [cartanRadius, rowNorm, height, m.property.1, m.property.2, norm_zero,
    max_eq_left (norm_nonneg _), max_eq_right (inv_nonneg.mpr (norm_nonneg _)), hb, norm_inv]
  rw [abs_eq_max_neg, Real.exp_monotone.map_max, Real.exp_neg,
    Real.exp_log (norm_pos_iff.mpr ha)]

theorem mem_truncationSet_iff_radius (T : ℝ) (x : G) :
    x ∈ (truncationData F).truncationSet T ↔ cartanRadius x ≤ Real.exp |T| := by
  rw [mem_truncationSet_iff]
  constructor
  · rintro ⟨k, hk, l, hl, m, rfl, hm⟩
    rw [cartanRadius_mul_right _ hl, cartanRadius_mul_left _ hk, cartanRadius_diagonal]
    exact Real.exp_le_exp.mpr hm
  · intro h
    obtain ⟨k, hk, l, hl, m, rfl⟩ := cartan x
    rw [cartanRadius_mul_right _ hl, cartanRadius_mul_left _ hk, cartanRadius_diagonal] at h
    exact ⟨k, hk, l, hl, m, rfl, Real.exp_le_exp.mp h⟩

theorem mem_truncationSet_iff_entries (T : ℝ) (x : G) :
    x ∈ (truncationData F).truncationSet T ↔ ∀ i j, ‖x.val i j‖ ≤ Real.exp |T| := by
  rw [mem_truncationSet_iff_radius, cartanRadius_le_iff]

theorem truncationSet_eq_preimage (T : ℝ) :
    (truncationData F).truncationSet T =
      (fun x : G => x.val) ⁻¹' Metric.closedBall 0 (Real.exp |T|) := by
  ext x
  rw [mem_truncationSet_iff_entries, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
    Matrix.norm_le_iff (Real.exp_pos _).le]

theorem truncationSet_zero : (truncationData F).truncationSet 0 = (integral F : Set G) := by
  ext x
  rw [mem_truncationSet_iff_entries, abs_zero, Real.exp_zero]
  rfl

theorem isClopen_truncationSet (T : ℝ) : IsClopen ((truncationData F).truncationSet T) := by
  constructor
  · rw [truncationSet_eq_preimage]
    exact Metric.isClosed_closedBall.preimage continuous_subtype_val
  · have e : (truncationData F).truncationSet T =
        ⋂ i, ⋂ j, (fun x : G => x.val i j) ⁻¹' Metric.closedBall 0 (Real.exp |T|) := by
      ext x
      simp only [mem_truncationSet_iff_entries, Set.mem_iInter, Set.mem_preimage,
        Metric.mem_closedBall, dist_zero_right]
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall (0 : F) (Real.exp_pos _).ne').preimage
        (show Continuous (fun x : G => x.val i j) by fun_prop)

omit [IsUltrametricDist F] in
theorem continuous_cartanRadius : Continuous (cartanRadius (F := F)) := by
  unfold cartanRadius rowNorm
  fun_prop

theorem eventually_subset_truncationSet {K : Set G} (hK : IsCompact K) :
    ∀ᶠ T : ℝ in atTop, K ⊆ (truncationData F).truncationSet T := by
  obtain ⟨r, hr⟩ := hK.bddAbove_image continuous_cartanRadius.continuousOn
  filter_upwards [eventually_ge_atTop r] with T hT
  intro x hx
  rw [mem_truncationSet_iff_radius]
  exact (hr (Set.mem_image_of_mem _ hx)).trans (hT.trans ((le_abs_self T).trans
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))))

section LocallyCompact

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [LocallyCompactSpace K]

theorem isCompact_truncationSet (T : ℝ) : IsCompact ((truncationData K).truncationSet T) := by
  let : ProperSpace K := ProperSpace.of_locallyCompactSpace K
  let : ProperSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (ProperSpace (Fin 2 → Fin 2 → K))
  rw [truncationSet_eq_preimage]
  exact SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_closedBall _ _)

theorem isCompact_integral : IsCompact (integral K : Set (SpecialLinearGroup (Fin 2) K)) := by
  rw [← truncationSet_zero]
  exact isCompact_truncationSet _

end LocallyCompact

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
