import Langlands.TraceFormula.GeometricKernel.CutCore

noncomputable section

open scoped Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic.AffineCuts

variable {idx E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Coordinates for the two nonconstant inequalities on a line. The index
`right` measures the coordinate, and `left` is negative on its unit vector. -/
structure OppositePair (l : idx → E →L[ℝ] ℝ) where
  right : idx
  left : idx
  axis : E
  right_one : l right axis = 1
  left_neg : l left axis < 0
  span : ∀ v : E, l right v • axis = v
  vanishes : ∀ i, i ≠ right → i ≠ left → l i = 0

namespace OppositePair

variable {l : idx → E →L[ℝ] ℝ} (P : OppositePair l)

theorem distinct : P.right ≠ P.left := by
  intro h
  have hn := P.left_neg
  rw [← h,P.right_one] at hn
  exact not_lt_of_ge zero_le_one hn

/-- The coordinate sends the unit vector of the pair to one. -/
def coord [ContinuousSMul ℝ E] : E ≃L[ℝ] ℝ where
  toFun := l P.right
  map_add' := map_add _
  map_smul' := map_smul _
  invFun t := t • P.axis
  left_inv := P.span
  right_inv t := by simp [P.right_one]
  continuous_toFun := (l P.right).continuous
  continuous_invFun := continuous_id.smul continuous_const

theorem linear_eq (i : idx) (v : E) : l i v = l P.right v * l i P.axis := by
  conv => lhs; rw [← P.span v,map_smul,smul_eq_mul]

end OppositePair

variable (a : AffineCuts idx E)

/-- Far enough along a ray with strictly increasing `i`-th coordinate,
the `i`-th inequality is the unique strict violation. -/
theorem exists_positive_singleton {K : Set E} (hK : IsCompact K)
    (hs : Function.support a.facetWeight ⊆ K) {i : idx} {v : E} (hi : 0 < a.linear i v)
    (b : ℝ) : ∃ t : ℝ, b < t ∧ a.positive (t • v) = {i} := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (a.linear i).continuous.continuousOn
  obtain ⟨t,ht⟩ := exists_gt (max b (max B (a.level i) / a.linear i v))
  obtain ⟨hb,h⟩ := max_lt_iff.mp ht
  rw [div_lt_iff₀ hi, ← smul_eq_mul, ← map_smul] at h
  obtain ⟨hB',hi'⟩ := max_lt_iff.mp h
  have hz : a.facetWeight (t • v) = 0 := by
    by_contra hn
    exact (not_le.mpr hB') ((Real.le_norm_self _).trans (hB _ (hs hn)))
  have he : (a.positive (t • v)).ncard = 1 := by
    exact_mod_cast (sub_eq_zero.mp hz).symm
  obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp he
  have hmem : i ∈ a.positive (t • v) := hi'
  rw [hj,Set.mem_singleton_iff] at hmem
  exact ⟨t,hb,hmem.symm ▸ hj⟩

theorem eq_of_linear_pos {K : Set E} (hK : IsCompact K)
    (hs : Function.support a.facetWeight ⊆ K) {i j : idx} {v : E}
    (hi : 0 < a.linear i v) (hj : 0 < a.linear j v) : i = j := by
  obtain ⟨t,ht,he⟩ := a.exists_positive_singleton hK hs hi (a.level j / a.linear j v)
  rw [div_lt_iff₀ hj, ← smul_eq_mul, ← map_smul] at ht
  have hm : j ∈ a.positive (t • v) := ht
  rwa [he,Set.mem_singleton_iff,eq_comm] at hm

/-- Even if constant cuts are present, compact support prevents them
from being strict whenever one linear part is positive somewhere. -/
theorem level_nonneg_of_linear_zero {K : Set E} (hK : IsCompact K)
    (hs : Function.support a.facetWeight ⊆ K) {i : idx} {v : E} (hi : 0 < a.linear i v)
    {j : idx} (hj : a.linear j = 0) : 0 ≤ a.level j := by
  obtain ⟨t,_,he⟩ := a.exists_positive_singleton hK hs hi 0
  by_contra! h
  have hm : j ∈ a.positive (t • v) := by simpa [positive,hj] using h
  rw [he,Set.mem_singleton_iff] at hm
  simp [← hm,hj] at hi

/-- Suppose the homogeneous weak inequalities cut out zero. Compact support
then forces a nontrivial space to be a line, with one nonconstant inequality
on each side. -/
theorem exists_oppositePair [Nontrivial E] {K : Set E} (hK : IsCompact K)
    (hs : Function.support a.facetWeight ⊆ K)
    (hcover : ∀ v : E, v ≠ 0 → ∃ i, 0 < a.linear i v) :
    Nonempty (OppositePair a.linear) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  obtain ⟨i,hi⟩ := hcover v hv
  let u := (a.linear i v)⁻¹ • v
  have hu : a.linear i u = 1 := by simp [u,hi.ne']
  have hu' : u ≠ 0 := fun h => by simp [h] at hu
  obtain ⟨j,hj⟩ := hcover (-u) (neg_ne_zero.mpr hu')
  rw [map_neg,neg_pos] at hj
  have hker (w : E) (hw : a.linear i w = 0) : w = 0 := by
    by_contra hn
    obtain ⟨k,hk⟩ := hcover w hn
    obtain ⟨t,ht⟩ := exists_gt (-a.linear k u / a.linear k w)
    have hi' : 0 < a.linear i (u + t • w) := by simp [hu,hw]
    have hk' : 0 < a.linear k (u + t • w) := by
      rw [map_add, map_smul (a.linear k) t, smul_eq_mul]
      linarith only [(div_lt_iff₀ hk).mp ht]
    rw [← a.eq_of_linear_pos hK hs hi' hk',hw] at hk
    exact lt_irrefl _ hk
  have hspan (w : E) : a.linear i w • u = w := by
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub,map_smul,smul_eq_mul,hu,mul_one,sub_self]
  refine ⟨⟨i,j,u,hu,hj,hspan,?_⟩⟩
  intro k hki hkj
  have hku : a.linear k u = 0 := by
    rcases lt_trichotomy (a.linear k u) 0 with h|h|h
    · exact (hkj (a.eq_of_linear_pos hK hs (v := -u) (by simpa using h)
        (by simpa using hj))).elim
    · exact h
    · exact (hki (a.eq_of_linear_pos hK hs h (by rw [hu]; exact one_pos))).elim
  ext w
  rw [← hspan w,map_smul,hku,smul_zero]
  rfl

end Langlands.TraceFormula.GeometricKernel.Adelic.AffineCuts
