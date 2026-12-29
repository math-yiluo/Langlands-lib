import Langlands.TraceFormula.Ordinary.SpectralCutoff
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Compactness on a closed orthogonal sum by removing large blocks. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped InnerProductSpace
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)

namespace Langlands.TraceFormula.Ordinary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) {I : Type*} (V : I → Submodule ℂ E)

/-- Indices where the restriction of the operator exceeds a given norm threshold. -/
def largeBlocks (δ : ℝ) : Set I := {i | ∃ x ∈ V i, δ * ‖x‖ < ‖T x‖}

private theorem adjoint_lower {δ : ℝ} {x : E} (hx : δ * ‖x‖ < ‖T x‖) (hd : 0 < δ) :
    δ * ‖T x‖ < ‖adjoint T (T x)‖ := by
  have hp : 0 < ‖T x‖ := lt_of_le_of_lt (by positivity) hx
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => by simp [h] at hp)
  apply lt_of_mul_lt_mul_right _ hx'.le
  calc
    δ * ‖T x‖ * ‖x‖ = δ * ‖x‖ * ‖T x‖ := by ring
    _ < ‖T x‖ * ‖T x‖ := mul_lt_mul_of_pos_right hx hp
    _ = ‖⟪adjoint T (T x), x⟫_ℂ‖ := by
      rw [adjoint_inner_left, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), sq]
    _ ≤ _ := norm_inner_le_norm _ _

/-- A large block with finite image contains a unit eigenvector of `T T*`
whose eigenvalue has inverse of norm at most `1 / δ²`. -/
theorem exists_reproduced_of_largeBlock {δ : ℝ} (hd : 0 < δ) {i : I}
    (hi : i ∈ largeBlocks T V δ) {S : Submodule ℂ E} [FiniteDimensional ℂ S]
    (hs : S ≤ V i) (ht : ∀ x ∈ V i, T x ∈ S)
    (ha : ∀ x ∈ V i, adjoint T x ∈ V i) :
    ∃ e ∈ S, ‖e‖ = 1 ∧ ∃ c : ℂ, ‖c‖ ≤ (δ ^ 2)⁻¹ ∧ c • T (adjoint T e) = e := by
  obtain ⟨x, hx, hl⟩ := hi
  let z : S := ⟨T x, ht x hx⟩
  have hz : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hl
  let A : S →L[ℂ] S := (T ∘L adjoint T ∘L S.subtypeL).codRestrict S
    (fun v => ht _ (ha _ (hs v.property)))
  have hA : IsSelfAdjoint A := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    change ⟪T (adjoint T u.val), v.val⟫_ℂ = ⟪u.val, T (adjoint T v.val)⟫_ℂ
    rw [← adjoint_inner_right T, ← adjoint_inner_left T]
  have hq : δ ^ 2 * ‖z‖ ^ 2 < A.reApplyInnerSelf z := by
    change δ ^ 2 * ‖T x‖ ^ 2 < RCLike.re ⟪T (adjoint T (T x)), T x⟫_ℂ
    rw [← adjoint_inner_right, inner_self_eq_norm_sq, ← mul_pow]
    exact pow_lt_pow_left₀ (adjoint_lower T hl hd) (by positivity) (by decide)
  have := FiniteDimensional.proper_rclike ℂ S
  have hmem : z ∈ Metric.sphere (0 : S) ‖z‖ := by simp
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : S) ‖z‖).exists_isMaxOn ⟨z, hmem⟩
    A.reApplyInnerSelf_continuous.continuousOn
  have hvn : ‖v‖ = ‖z‖ := by simpa using hv
  have hvp : 0 < ‖v‖ := hvn.symm ▸ hz
  have hev : T (adjoint T v.val) = (A.rayleighQuotient v : ℂ) • v.val := by
    have hext : IsMaxOn A.reApplyInnerSelf (Metric.sphere 0 ‖v‖) v := by rwa [hvn]
    exact congrArg Subtype.val (hA.eq_smul_self_of_isLocalExtrOn (Or.inr hext.isLocalMaxOn))
  have hbig : δ ^ 2 < A.rayleighQuotient v := by
    apply (lt_div_iff₀ (by positivity : 0 < ‖v‖ ^ 2)).mpr
    rw [hvn]
    exact hq.trans_le (hmax hmem)
  have hpos : 0 < A.rayleighQuotient v := lt_trans (by positivity) hbig
  have hn : v.val ≠ 0 := norm_pos_iff.mp hvp
  refine ⟨(‖v.val‖⁻¹ : ℂ) • v.val, S.smul_mem _ v.property, norm_smul_inv_norm hn,
    (A.rayleighQuotient v : ℂ)⁻¹, ?_, ?_⟩
  · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hbig.le
  · rw [map_smul, map_smul, hev, smul_comm, inv_smul_smul₀ (by exact_mod_cast hpos.ne')]

variable {V}

omit [CompleteSpace E] in
private theorem norm_projection_small (ho : Pairwise fun i j => V i ⟂ V j)
    (ht : ∀ i, ∀ x ∈ V i, T x ∈ V i) {δ : ℝ} (hd : 0 < δ)
    (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (hW : ∀ i ∈ largeBlocks T V δ, ∀ x ∈ V i, T x ∈ W)
    (x : E) (hx : x ∈ (⨆ i, V i).topologicalClosure) :
    ‖Wᗮ.starProjection (T x)‖ ≤ δ * ‖x‖ := by
  classical
  let C := {y : E | ‖Wᗮ.starProjection (T y)‖ ≤ δ * ‖y‖}
  have hc : IsClosed C := isClosed_le (Wᗮ.starProjection.continuous.comp T.continuous).norm
    (continuous_const.mul continuous_norm)
  refine closure_minimal (s := (↑(⨆ i, V i) : Set E)) ?_ hc hx
  intro y hy
  obtain ⟨t, ht'⟩ := Submodule.mem_iSup_iff_exists_finset.mp hy
  obtain ⟨u, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum V y).mp ht'
  let w : ∀ i, V i := fun i =>
    if i ∈ largeBlocks T V δ then 0 else ⟨T (u i), ht _ _ (u i).property⟩
  have hsmall (i : I) : ‖(w i : E)‖ ≤ δ * ‖(u i : E)‖ := by
    dsimp only [w]
    split
    · simp only [Submodule.coe_zero, norm_zero]
      positivity
    · rename_i hi
      exact le_of_not_gt fun h => hi ⟨u i, (u i).property, h⟩
  have heq : Wᗮ.starProjection (T (∑ i ∈ t, (u i : E))) =
      Wᗮ.starProjection (∑ i ∈ t, (w i : E)) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w]
    split
    · rename_i hi
      rw [Submodule.coe_zero, map_zero, Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.mpr (hW i hi _ (u i).property), sub_self]
    · rfl
  change ‖Wᗮ.starProjection (T (∑ i ∈ t, (u i : E)))‖ ≤ δ * ‖∑ i ∈ t, (u i : E)‖
  rw [heq]
  refine (Wᗮ.norm_starProjection_apply_le _).trans ?_
  have hor := orthogonalFamily_iff_pairwise.mpr ho
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (hor.norm_sum w t).le.trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (hor.norm_sum u t).ge (sq_nonneg δ)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hsmall i) _

/-- Finite rank on each block and only finitely many large blocks at every
positive threshold imply compactness on the closed orthogonal sum. -/
theorem compact_of_finite_largeBlocks (ho : Pairwise fun i j => V i ⟂ V j)
    (D : Submodule ℂ E) (hD : D ≤ (⨆ i, V i).topologicalClosure)
    (hf : ∀ i, ∃ S : Submodule ℂ E, FiniteDimensional ℂ S ∧ S ≤ V i ∧ ∀ x ∈ V i, T x ∈ S)
    (h : ∀ δ : ℝ, 0 < δ → Finite (largeBlocks T V δ)) :
    IsCompactOperator (T ∘L D.subtypeL) := by
  choose S hs hle ht using hf
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let W := ⨆ i : largeBlocks T V (ε / 2), S i.val
  have := h (ε / 2) (half_pos hε)
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_iSup _
  have hi : IsCompactOperator (id : W → W) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  refine ⟨W.starProjection ∘L T ∘L D.subtypeL,
    (hi.comp_clm (W.orthogonalProjectionOnto ∘L T ∘L D.subtypeL)).clm_comp W.subtypeL, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le ?_) (half_lt_self hε)
  intro y
  change ‖T y.val - W.starProjection (T y.val)‖ ≤ ε / 2 * ‖y.val‖
  rw [← Submodule.starProjection_orthogonal_val]
  refine norm_projection_small T ho (fun i x hx => hle i (ht i x hx)) (half_pos hε) W
    (fun i hi x hx => ?_) y.val (hD y.property)
  exact (le_iSup (fun i : largeBlocks T V (ε / 2) => S i.val) ⟨i, hi⟩) (ht i x hx)

end Langlands.TraceFormula.Ordinary
