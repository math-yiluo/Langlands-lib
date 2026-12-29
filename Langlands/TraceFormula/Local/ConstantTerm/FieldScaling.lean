import Langlands.AlgebraicGeometry.PointTopology.LocalFieldInverseBound
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Pointwise

namespace Langlands.TraceFormula.Local.ConstantTerm.GLTwo

open Langlands.AlgebraicGeometry.PointTopology

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
  [T2Space F] [LocallyCompactSpace F]

open Classical in
/-- The scaling character of the additive Haar measure on `F`, extended by zero at zero. -/
def scale : F →*₀ ℝ≥0 where
  toFun x := if h : x = 0 then 0 else distribHaarChar F (Units.mk0 x h)
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ↓reduceDIte, show Units.mk0 (1 : F) one_ne_zero = 1 from Units.ext rfl,
      map_one]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_ne_zero hx hy, hx, hy, ↓reduceDIte, ← map_mul]
    exact congrArg (distribHaarChar F) (Units.ext rfl)

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

private theorem scale_volume (μ : Measure F) [μ.IsAddHaarMeasure] {x : F} (hx : x ≠ 0)
    (S : Set F) : (scale x : ℝ≥0∞) * μ S = μ ((fun y => x * y) '' S) := by
  classical
  have h : scale x = distribHaarChar F (Units.mk0 x hx) := by
    change (if h : x = 0 then 0 else distribHaarChar F (Units.mk0 x h)) = _
    simp only [hx, ↓reduceDIte]
  rw [h, distribHaarChar_mul μ]
  rfl

theorem scale_bounded {S : Set F} (hS : IsCompact S) :
    ∃ D : ℝ≥0, ∀ x ∈ S, scale x ≤ D := by
  let μ : Measure F := Measure.addHaar
  obtain ⟨V, hV, hv⟩ := exists_compact_mem_nhds (0 : F)
  have hp := (Measure.measure_pos_of_mem_nhds μ hv).ne'
  have h0 : 0 < (μ V).toNNReal := ENNReal.toNNReal_pos hp hV.measure_lt_top.ne
  refine ⟨(μ (S * V)).toNNReal / (μ V).toNNReal, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  apply (le_div_iff₀ h0).mpr
  have h : (scale x : ℝ≥0∞) * μ V ≤ μ (S * V) := by
    rw [scale_volume μ hx0]
    exact measure_mono (fun _ ⟨y, hy, he⟩ => ⟨x, hx, y, hy, he⟩)
  simpa using ENNReal.toNNReal_mono (hS.mul hV).measure_lt_top.ne h

omit [T2Space F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] in
theorem compact_mul_small {S : Set F} (hS : IsCompact S) {U : Set F} (hU : U ∈ 𝓝 (0 : F)) :
    ∀ᶠ x in 𝓝 (0 : F), ∀ y ∈ S, x * y ∈ U := by
  refine hS.eventually_forall_of_forall_eventually fun y _ => ?_
  have h := continuous_mul.tendsto ((0 : F), y)
  rw [zero_mul] at h
  exact h hU

theorem scale_lt_one (hnd : ¬ DiscreteTopology F) : ∃ t : F, t ≠ 0 ∧ scale t < 1 := by
  let μ : Measure F := Measure.addHaar
  obtain ⟨a, ha, ht⟩ := exists_ne_zero_tendsto_pow_zero hnd
  obtain ⟨V, hV, hv⟩ := exists_compact_mem_nhds (0 : F)
  have hne : ∀ᶠ n : ℕ in atTop, a ^ n ∈ interior V := ht (interior_mem_nhds.mpr hv)
  obtain ⟨n, hn⟩ := hne.exists
  obtain ⟨U, W, hU, hW, hu, hw, hd⟩ := t2_separation (pow_ne_zero n ha)
  obtain ⟨m, hm⟩ := (ht.eventually (compact_mul_small hV
    (inter_mem hv (hW.mem_nhds hw)))).exists
  let S := (fun x => a ^ m * x) '' V
  have hS : S ⊆ V ∩ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hm x hx
  have hd' : Disjoint S (U ∩ interior V) :=
    hd.symm.mono (hS.trans inter_subset_right) inter_subset_left
  have hl : μ S + μ (U ∩ interior V) ≤ μ V := by
    rw [← measure_union hd' (hU.inter isOpen_interior).measurableSet]
    exact measure_mono (union_subset (hS.trans inter_subset_left)
      (inter_subset_right.trans interior_subset))
  have hp := (hU.inter isOpen_interior).measure_pos μ ⟨_, hu, hn⟩
  refine ⟨a ^ m, pow_ne_zero m ha, ?_⟩
  by_contra! he
  have hle : μ V ≤ μ S := by
    unfold S
    rw [← scale_volume μ (pow_ne_zero m ha)]
    exact le_mul_of_one_le_left' (by exact_mod_cast he)
  exact (not_lt_of_ge hl) (lt_of_le_of_lt hle
    (ENNReal.lt_add_right (ne_top_of_le_ne_top hV.measure_lt_top.ne (le_of_add_le_left hl)) hp.ne'))

theorem scale_compact_bound (hnd : ¬ DiscreteTopology F) (D : ℝ≥0) :
    ∃ S : Set F, IsCompact S ∧ ∀ x : F, scale x ≤ D → x ∈ S := by
  obtain ⟨t, ht, ht'⟩ := scale_lt_one hnd
  obtain ⟨S, hS, hs⟩ := exists_isCompact_mem_or_inv_mem hnd
  obtain ⟨A, ha⟩ := scale_bounded hS
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1 / (D * A + 1) by positivity) ht'
  have hn' := (lt_div_iff₀ (by positivity : 0 < D * A + 1)).mp hn
  refine ⟨_, hS.image (continuous_const (y := (t ^ n)⁻¹) |>.mul continuous_id), fun x hx => ?_⟩
  have h : t ^ n * x ∈ S := by
    rcases hs (t ^ n * x) with h | h
    · exact h
    by_cases hz : t ^ n * x = 0
    · simpa [hz] using h
    have h1 : 1 ≤ scale t ^ n * (D * A + 1) := by
      calc
        1 = scale (t ^ n * x) * scale ((t ^ n * x)⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ hz, map_one]
        _ ≤ scale t ^ n * (D * A) := by
          rw [map_mul, map_pow, mul_assoc]
          gcongr
          exact ha _ h
        _ ≤ _ := mul_le_mul_of_nonneg_left le_self_add (by positivity)
    exact (hn'.not_ge h1).elim
  exact ⟨_, h, inv_mul_cancel_left₀ (pow_ne_zero n ht) x⟩

theorem scale_add_bound (hnd : ¬ DiscreteTopology F) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ x y : F, scale (x + y) ≤ C * max (scale x) (scale y) := by
  obtain ⟨S, hS, hs⟩ := scale_compact_bound hnd 1
  obtain ⟨C, hc⟩ := scale_bounded (hS.add hS)
  have h (x y : F) (hy : scale y ≤ scale x) : scale (x + y) ≤ max 1 C * scale x := by
    by_cases hx : x = 0
    · simp [hx] at hy ⊢
      exact hy
    have hp : 0 < scale x := pos_iff_ne_zero.mpr ((map_ne_zero (scale (F := F))).mpr hx)
    have h1 := hs 1 (by simp)
    have h2 := hs (y / x) (by rwa [map_div₀, div_le_one hp])
    have he : x + y = (1 + y / x) * x := by rw [add_mul, one_mul, div_mul_cancel₀ _ hx]
    rw [he, map_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (hc _ ⟨_, h1, _, h2, rfl⟩)
      (le_max_right 1 C)) hp.le
  refine ⟨max 1 C, le_max_left _ _, fun x y => ?_⟩
  rcases le_total (scale x) (scale y) with hxy | hxy
  · rw [add_comm, max_eq_right hxy]
    exact h y x hxy
  · rw [max_eq_left hxy]
    exact h x y hxy

end Langlands.TraceFormula.Local.ConstantTerm.GLTwo
