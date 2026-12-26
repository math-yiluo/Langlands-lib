import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Tactic

/-! # Compactness from finite spectral windows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped InnerProductSpace ComplexConjugate

namespace Langlands.TraceFormula.Ordinary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The algebraic sum of the blocks whose parameters have modulus at most `L`. -/
def blockWindow (V : ℂ → Submodule ℂ E) (L : ℝ) : Submodule ℂ E :=
  ⨆ s : {s : ℂ // ‖s‖ ≤ L}, V s.val

/-- A diagonal contraction on the pairings with orthogonal blocks bounds the norm
on the closure of their sum. The individual blocks need not be closed. -/
theorem norm_le_of_block_contraction {V : ℂ → Submodule ℂ E}
    (ho : Pairwise fun s t => V s ⟂ V t) {x z : E}
    (hx : x ∈ (⨆ s, V s).topologicalClosure) (a : ℂ → ℂ) (ha : ∀ s, ‖a s‖ ≤ 1)
    (he : ∀ s, ∀ v ∈ V s, ⟪v, x⟫_ℂ = a s * ⟪v, z⟫_ℂ) : ‖x‖ ≤ ‖z‖ := by
  classical
  have hor := orthogonalFamily_iff_pairwise.mpr ho
  have h : ‖⟪x, x⟫_ℂ‖ ≤ ‖x‖ * ‖z‖ := by
    let S := {v : E | ‖⟪v, x⟫_ℂ‖ ≤ ‖v‖ * ‖z‖}
    have hS : IsClosed S := isClosed_le (continuous_id.inner continuous_const).norm
      (continuous_norm.mul continuous_const)
    refine closure_minimal (s := (↑(⨆ s, V s) : Set E)) ?_ hS hx
    intro v hv
    obtain ⟨t, ht⟩ := Submodule.mem_iSup_iff_exists_finset.mp hv
    obtain ⟨u, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum V v).mp ht
    let w : ∀ s, V s := fun s => conj (a s) • u s
    have hle : ‖∑ s ∈ t, (w s : E)‖ ≤ ‖∑ s ∈ t, (u s : E)‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      refine (hor.norm_sum w t).le.trans (le_trans ?_ (hor.norm_sum u t).ge)
      apply Finset.sum_le_sum
      intro s _
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [show w s = conj (a s) • u s from rfl, norm_smul, RCLike.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha s)
    have hpair : ⟪∑ s ∈ t, (u s : E), x⟫_ℂ = ⟪∑ s ∈ t, (w s : E), z⟫_ℂ := by
      rw [sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun s _ => ?_
      change ⟪(u s : E), x⟫_ℂ = ⟪conj (a s) • (u s : E), z⟫_ℂ
      rw [he s _ (u s).property, inner_smul_left, starRingEnd_self_apply]
    change ‖⟪∑ s ∈ t, (u s : E), x⟫_ℂ‖ ≤ _
    rw [hpair]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at h
  by_cases hz : x = 0
  · simp [hz]
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hz)

/-- The error in projecting to a finite window is bounded by one derivative. -/
theorem blockWindow_error {V : ℂ → Submodule ℂ E} {L : ℝ} (hL : 0 < L)
    [(blockWindow V L).HasOrthogonalProjection] (ho : Pairwise fun s t => V s ⟂ V t)
    {x z : E} (hx : x ∈ (⨆ s, V s).topologicalClosure)
    (he : ∀ s, ∀ v ∈ V s, ⟪v, z⟫_ℂ = s * ⟪v, x⟫_ℂ) :
    L * ‖x - (blockWindow V L).starProjection x‖ ≤ ‖z‖ := by
  let W := blockWindow V L
  have hw : W ≤ ⨆ s, V s := iSup_le fun s => le_iSup V s.val
  have hm := (⨆ s, V s).le_topologicalClosure (hw (W.starProjection_apply_mem x))
  let a (s : ℂ) := if ‖s‖ ≤ L then (0 : ℂ) else (L : ℂ) / s
  have ha (s : ℂ) : ‖a s‖ ≤ 1 := by
    unfold a
    split
    · simp
    · rename_i h
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le]
      exact div_le_one_of_le₀ (le_of_not_ge h) (norm_nonneg _)
  have hnorm : L * ‖x - W.starProjection x‖ = ‖(L : ℂ) • (x - W.starProjection x)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  rw [hnorm]
  refine norm_le_of_block_contraction ho
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ hx hm)) a ha ?_
  intro s v hv
  rw [inner_smul_right]
  by_cases hs : ‖s‖ ≤ L
  · have hvW : v ∈ W := le_iSup (fun u : {s : ℂ // ‖s‖ ≤ L} => V u.val) ⟨s, hs⟩ hv
    have hzero := W.sub_starProjection_mem_orthogonal x v hvW
    rw [hzero, mul_zero, show a s = 0 by simp [a, hs], zero_mul]
  · have horth : V s ⟂ W := by
      refine Submodule.isOrtho_iSup_right.mpr fun u => ho ?_
      exact fun h => hs (h.symm ▸ u.property)
    have hn : s ≠ 0 := fun h => hs (by rw [h, norm_zero]; exact hL.le)
    rw [inner_sub_right, horth.inner_eq hv (W.starProjection_apply_mem x), sub_zero,
      he s v hv, show a s = (L : ℂ) / s by simp [a, hs], ← mul_assoc, div_mul_cancel₀ _ hn]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace E]

/-- Finite windows and a bounded operator realizing the eigenvalue-weighted
pairings suffice for compactness, independently of the growth of the dimensions. -/
theorem compact_of_finite_blockWindows {V : ℂ → Submodule ℂ E}
    (ho : Pairwise fun s t => V s ⟂ V t)
    (hf : ∀ L : ℝ, 1 ≤ L → FiniteDimensional ℂ (blockWindow V L))
    (T B : H →L[ℂ] E) (hx : ∀ y, T y ∈ (⨆ s, V s).topologicalClosure)
    (he : ∀ y s, ∀ v ∈ V s, ⟪v, B y⟫_ℂ = s * ⟪v, T y⟫_ℂ) : IsCompactOperator T := by
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let L := max 1 (‖B‖ / (ε / 2))
  have hL : 1 ≤ L := le_max_left _ _
  have hpos : 0 < L := zero_lt_one.trans_le hL
  let W := blockWindow V L
  let : FiniteDimensional ℂ W := hf L hL
  have hi : IsCompactOperator (id : W → W) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  refine ⟨W.starProjection ∘L T, (hi.comp_clm (W.orthogonalProjectionOnto ∘L T)).clm_comp W.subtypeL, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le ?_) (half_lt_self hε)
  intro y
  apply le_of_mul_le_mul_left _ hpos
  refine (blockWindow_error hpos ho (hx y) (he y)).trans ((B.le_opNorm y).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hε)).mp (le_max_right _ _)) (norm_nonneg _)

end Langlands.TraceFormula.Ordinary
