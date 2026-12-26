import Langlands.Analysis.OperatorKernelEstimate
import Langlands.Analysis.HilbertSchmidtCompactProof
import Langlands.Analysis.HilbertSchmidtIdealProof

/-! # Compact-valued continuous kernels on the compact picture -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Pointwise compactness for a norm-continuous family of operators. -/
def HasCompactValues {Y : Type*} [TopologicalSpace Y] (B : C(Y, E →L[ℂ] E)) : Prop :=
  ∀ y, IsCompactOperator (B y)

/-- The Bochner integral of compact operators is compact, including the
zero value assigned to a nonintegrable function. -/
theorem compact_integral {U : Type*} [MeasurableSpace U] (α : Measure U)
    {A : U → E →L[ℂ] E} (hc : ∀ u, IsCompactOperator (A u)) :
    IsCompactOperator (∫ u, A u ∂α : E →L[ℂ] E) := by
  let S := compactOperator (RingHom.id ℂ) E E
  have hS : IsClosed (S : Set (E →L[ℂ] E)) := isClosed_setOfPred_isCompactOperator
  let : CompleteSpace S := hS.completeSpace_coe
  let B : U → S := fun u => ⟨A u, hc u⟩
  change (∫ u, S.subtypeₗᵢ (B u) ∂α) ∈ S
  rw [S.subtypeₗᵢ.integral_comp_comm]
  exact (∫ u, B u ∂α).property

omit [CompleteSpace E] in
/-- One finite-dimensional output space suffices for the whole compact family. -/
theorem compact_family_projection (B : C(X, E →L[ℂ] E))
    (hB : HasCompactValues B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Submodule ℂ E) (_ : FiniteDimensional ℂ W),
      ∀ x, ‖B x - W.starProjection ∘L B x‖ ≤ ε := by
  obtain ⟨S, hs, hf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_range B.continuous).totallyBounded (ε / 2) (half_pos hε)
  let ball := Metric.closedBall (0 : E) 1
  have hc : IsCompact (⋃ T ∈ S, closure (T '' ball)) := by
    apply hf.isCompact_biUnion
    intro T ht
    obtain ⟨x, rfl⟩ := hs ht
    exact (hB x).isCompact_closure_image_closedBall 1
  obtain ⟨A, -, hA, hnet⟩ := Metric.finite_approx_of_totallyBounded hc.totallyBounded
    (ε / 2) (half_pos hε)
  let W := Submodule.span ℂ A
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ hA
  refine ⟨W, inferInstance, fun x => ContinuousLinearMap.opNorm_le_of_unit_norm hε.le ?_⟩
  intro v hv
  obtain ⟨T, ht, hx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_range_self x))
  have hm : v ∈ ball := Metric.mem_closedBall.mpr (by rw [dist_zero_right, hv])
  obtain ⟨a, ha, hta⟩ := Set.mem_iUnion₂.mp (hnet (Set.mem_iUnion₂.mpr
    ⟨T, ht, subset_closure (Set.mem_image_of_mem T hm)⟩))
  have hn : ‖B x v - T v‖ ≤ ε / 2 := by
    have h := (B x - T).le_opNorm v
    rw [hv, mul_one] at h
    exact h.trans (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx).le)
  change ‖B x v - W.starProjection (B x v)‖ ≤ ε
  rw [Submodule.starProjection_minimal]
  have hb : BddBelow (Set.range fun w : W => ‖B x v - w.val‖) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact norm_nonneg _
  refine (ciInf_le hb (⟨a, Submodule.subset_span ha⟩ : W)).trans ?_
  change ‖B x v - a‖ ≤ ε
  have hu : ‖T v - a‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hta).le
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T v) _).trans
    ((add_le_add hn hu).trans (add_halves ε).le)

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  [SecondCountableTopologyEither X E] (B : C(X × X, E →L[ℂ] E))

/-- Continuous integral kernels with compact operator entries act compactly
on the full space of square-integrable sections. -/
theorem compact_continuousOperatorKernel (hB : HasCompactValues B) :
    IsCompactOperator (continuousOperatorKernel μ B) := by
  let K := continuousOperatorKernelCLM (E := E) μ
  let S := {A : C(X × X, E →L[ℂ] E) | IsCompactOperator (K A)}
  have hc : IsClosed S := isClosed_setOfPred_isCompactOperator.preimage K.continuous
  suffices B ∈ closure S from hc.closure_subset this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨W, hW, hproj⟩ := compact_family_projection B hB (half_pos hε)
  let P := W.starProjection
  let A : C(X × X, E →L[ℂ] E) := ⟨fun x => P ∘L B x, continuous_const.clm_comp B.continuous⟩
  refine ⟨A, ?_, ?_⟩
  · have hp : IsHilbertSchmidt P := by
      obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ W
      let := b.orthonormal.linearIndependent.finite_of_isNoetherian
      let := Fintype.ofFinite s
      have hi : IsHilbertSchmidt W.subtypeL := ⟨s, b, (hasSum_fintype _).summable⟩
      exact isHilbertSchmidt_precomp _ W.orthogonalProjectionOnto hi
    obtain ⟨s, b, hb⟩ := isHilbertSchmidt_adjoint _ hp
    apply hilbertSchmidtCompact _ _
    refine isHilbertSchmidt_continuousOperatorKernel μ A s b
      (‖B‖ ^ 2 * ∑' i, ‖P.adjoint (b i)‖ ^ 2) ?_
    intro x y t
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hb.sum_le_tsum t (fun _ _ => sq_nonneg _)) (sq_nonneg ‖B‖))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖(P ∘L B (x, y)).adjoint (b i)‖ ^ 2 ≤ _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine ((B (x, y)).adjoint.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right (B.norm_coe_le_norm _) (norm_nonneg _)
  · rw [dist_eq_norm]
    exact ((ContinuousMap.norm_le _ (half_pos hε).le).mpr hproj).trans_lt (half_lt_self hε)

end Langlands.TraceFormula.Ordinary
