import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic

noncomputable section

open MeasureTheory
open scoped Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

/-- A family of strict affine tests `level i < linear i v`. Equality belongs to
    the nonpositive side. -/
structure AffineCuts (idx E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] where
  linear : idx → E →L[ℝ] ℝ
  level : idx → ℝ

namespace AffineCuts

variable {idx E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  (a : AffineCuts idx E)

/-- The indices at which the inequality is strictly positive. -/
def positive (v : E) : Set idx := {i | a.level i < a.linear i v}

/-- The possibly empty region with exactly the prescribed strict inequalities. -/
def cell (s : Set idx) : Set E := {v | a.positive v = s}

theorem cell_eq_iInter (s : Set idx) :
    a.cell s = ⋂ i, if i ∈ s then {v | a.level i < a.linear i v}
      else {v | a.linear i v ≤ a.level i} := by
  ext v
  simp only [cell,Set.mem_ofPred_eq,Set.mem_iInter]
  constructor
  · intro h i
    rw [← h]
    change v ∈ if a.level i < a.linear i v then _ else _
    split
    · assumption
    · exact le_of_not_gt (by assumption)
  · intro h
    ext i
    change (a.level i < a.linear i v) ↔ _
    specialize h i
    split at h
    · exact iff_of_true h (by assumption)
    · exact iff_of_false (not_lt.mpr (show a.linear i v ≤ a.level i from h)) (by assumption)

theorem convex_cell (s : Set idx) : Convex ℝ (a.cell s) := by
  rw [cell_eq_iInter]
  apply convex_iInter
  intro i
  split
  · exact convex_halfSpace_gt (a.linear i).toLinearMap.isLinear _
  · exact convex_halfSpace_le (a.linear i).toLinearMap.isLinear _

variable (w : Set idx → ℤ)

/-- The whole cell lies in the support whenever its coefficient is nonzero. -/
theorem cell_subset_support {s : Set idx} (hs : w s ≠ 0) :
    a.cell s ⊆ Function.support (fun v => (w (a.positive v) : ℂ)) := by
  intro v hv
  change a.positive v = s at hv
  change (w (a.positive v) : ℂ) ≠ 0
  rw [hv]
  exact_mod_cast hs

variable [Finite idx] [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_cell (s : Set idx) : MeasurableSet (a.cell s) := by
  rw [cell_eq_iInter]
  apply MeasurableSet.iInter
  intro i
  split
  · exact (isOpen_lt continuous_const (a.linear i).continuous).measurableSet
  · exact (isClosed_le (a.linear i).continuous continuous_const).measurableSet

/-- Finite signed sum of volumes with zero coefficients removed. -/
def volumeSum (μ : Measure E) : ℂ :=
  letI := Fintype.ofFinite (Set idx)
  ∑ s : Set idx with w s ≠ 0, μ.real (a.cell s) • (w s : ℂ)

variable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- A compactly supported function of the sign pattern is integrable, and
its integral is a signed sum of the volumes of bounded cells. -/
theorem integral_eq_volumeSum {K : Set E} (hK : IsCompact K)
    (hs : Function.support (fun v => (w (a.positive v) : ℂ)) ⊆ K) :
    Integrable (fun v => (w (a.positive v) : ℂ)) μ ∧
    (∫ v, (w (a.positive v) : ℂ) ∂μ) = a.volumeSum w μ := by
  let := Fintype.ofFinite (Set idx)
  let J := Finset.univ.filter fun s : Set idx => w s ≠ 0
  let f := fun s => (a.cell s).indicator (fun _ => (w s : ℂ))
  have hi : ∀ s ∈ J, Integrable (f s) μ := by
    intro s h
    have hsub := (a.cell_subset_support w (Finset.mem_filter.mp h).2).trans hs
    exact (integrable_indicator_iff (a.measurableSet_cell s)).mpr
      (integrableOn_const (ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hK.measure_lt_top)))
  have he : (fun v => (w (a.positive v) : ℂ)) = fun v => ∑ s ∈ J, f s v := by
    funext v
    rw [Finset.sum_eq_single (a.positive v)]
    · exact (Set.indicator_of_mem (show v ∈ a.cell (a.positive v) from rfl)
        (fun _ => (w (a.positive v) : ℂ))).symm
    · intro s _ hn
      exact Set.indicator_of_notMem (show v ∉ a.cell s from Ne.symm hn) _
    · intro h
      have hz : w (a.positive v) = 0 := by simpa [J] using h
      simp [f,hz]
  rw [he]
  refine ⟨integrable_finsetSum J hi,?_⟩
  rw [integral_finsetSum J hi]
  exact Finset.sum_congr rfl fun s _ => integral_indicator_const _ (a.measurableSet_cell s)

end AffineCuts

end Langlands.TraceFormula.GeometricKernel.Adelic
