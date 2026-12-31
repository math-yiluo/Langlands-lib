import Langlands.TraceFormula.GeometricKernel.AffineCuts
import Mathlib.Data.Set.Card

noncomputable section

open MeasureTheory
open scoped Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic.AffineCuts

variable {idx E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  (a : AffineCuts idx E)

/-- Region on the closed side of every inequality. -/
def core : Set E := a.cell ∅

theorem mem_core_iff (v : E) : v ∈ a.core ↔ ∀ i, a.linear i v ≤ a.level i := by
  simp [core,cell_eq_iInter]

theorem isClosed_core : IsClosed a.core := by
  simp only [core,cell_eq_iInter,Set.notMem_empty,ite_false]
  exact isClosed_iInter fun i => isClosed_le (a.linear i).continuous continuous_const

theorem convex_core : Convex ℝ a.core := a.convex_cell _

theorem positive_subset_smul (hc : ∀ i, 0 ≤ a.level i) (v : E) {t : ℝ} (ht : 1 ≤ t) :
    a.positive v ⊆ a.positive (t • v) := by
  intro i hi
  change a.level i < a.linear i v at hi
  change a.level i < a.linear i (t • v)
  rw [map_smul,smul_eq_mul]
  exact hi.trans_le (le_mul_of_one_le_left (le_trans (hc i) hi.le) ht)

variable [Finite idx]

/-- Weight for an alternating sum with only a top term and one layer of facets. -/
def facetWeight (v : E) : ℂ := 1 - ((a.positive v).ncard : ℂ)

/-- If the facet weight vanishes off a compact set and the origin is in the
core, at most one strict inequality can hold at a point. -/
theorem ncard_positive_le_one (hc : ∀ i, 0 ≤ a.level i) {K : Set E} (hK : IsCompact K)
    (hs : Function.support a.facetWeight ⊆ K) (v : E) : (a.positive v).ncard ≤ 1 := by
  by_cases h : (a.positive v).Nonempty
  · obtain ⟨i,hi⟩ := h
    have hp : 0 < a.linear i v := (hc i).trans_lt hi
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (a.linear i).continuous.continuousOn
    let t := max 1 (B / a.linear i v + 1)
    have ht : 1 ≤ t := le_max_left _ _
    have hlt : B < a.linear i (t • v) := by
      rw [map_smul,smul_eq_mul,← div_lt_iff₀ hp]
      exact (lt_add_one _).trans_le (le_max_right _ _)
    have hz : a.facetWeight (t • v) = 0 := by
      by_contra hn
      have hle := hB _ (hs hn)
      exact (not_le.mpr hlt) ((Real.le_norm_self _).trans hle)
    have he : (a.positive (t • v)).ncard = 1 := by
      exact_mod_cast (sub_eq_zero.mp hz).symm
    exact (Set.ncard_mono (a.positive_subset_smul hc v ht)).trans he.le
  · rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty]
    exact Nat.zero_le _

theorem facetWeight_eq_indicator (hc : ∀ i, 0 ≤ a.level i) {K : Set E} (hK : IsCompact K)
    (hs : Function.support a.facetWeight ⊆ K) :
    a.facetWeight = a.core.indicator (fun _ => (1 : ℂ)) := by
  funext v
  by_cases hv : v ∈ a.core
  · rw [Set.indicator_of_mem hv,facetWeight,show a.positive v = ∅ from hv]
    simp
  · have hpos := (Set.ncard_pos (Set.toFinite _)).mpr
      (Set.nonempty_iff_ne_empty.mpr (show a.positive v ≠ ∅ from hv))
    have he := (a.ncard_positive_le_one hc hK hs v).antisymm hpos
    rw [Set.indicator_of_notMem hv,facetWeight,he]
    simp

omit [Finite idx] in
theorem isCompact_core {K : Set E} (hK : IsCompact K) (hs : Function.support a.facetWeight ⊆ K) :
    IsCompact a.core := by
  refine hK.of_isClosed_subset a.isClosed_core (fun v hv => hs ?_)
  simp [Function.mem_support,facetWeight,show a.positive v = ∅ from hv]

end Langlands.TraceFormula.GeometricKernel.Adelic.AffineCuts
