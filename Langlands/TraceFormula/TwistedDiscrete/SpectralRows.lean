import Langlands.TraceFormula.TwistedDiscrete.LabelTraceBound
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceNormBasisProof

/-! # Trace-norm estimates from summable spectral rows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u v w

section Row

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Compare the positive left modulus to one row of the operator. -/
theorem leftModulus_diagonal_le_of_row (T : E →L[ℂ] E) (y : E) (hy : ‖y‖ = 1)
    {c : ℝ} (hc : 0 ≤ c) (hr : ∀ x, ‖inner ℂ y (T x)‖ ≤ c * ‖x‖) :
    (inner ℂ y (leftModulus T y)).re ≤ c := by
  let M := leftModulus T
  have hM : M.adjoint = M := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (T * star T))).isSelfAdjoint
  have hsq : ‖M y‖ ^ 2 = ‖T.adjoint y‖ ^ 2 := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, hM,
      ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, ContinuousLinearMap.adjoint_adjoint]
    change (inner ℂ y ((M * M) y)).re = (inner ℂ y ((T * star T) y)).re
    rw [show M * M = T * star T from CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg T)]
  have hadj : ‖T.adjoint y‖ ≤ c := by
    have h := (Complex.re_le_norm _).trans (hr (T.adjoint y))
    rw [← ContinuousLinearMap.adjoint_inner_left] at h
    change RCLike.re (inner ℂ (T.adjoint y) (T.adjoint y)) ≤ _ at h
    rw [inner_self_eq_norm_sq] at h
    by_contra! hlt
    nlinarith
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm y (M y)).trans ?_)
  rw [hy, one_mul]
  nlinarith [norm_nonneg (M y), norm_nonneg (T.adjoint y)]

/-- One summable row estimate gives trace class and a quantitative bound in
any other Hilbert basis. -/
theorem traceNorm_le_of_rows {ι : Type w} (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (hr : ∀ i x, ‖inner ℂ (b i) (T x)‖ ≤ c i * ‖x‖) :
    IsTraceClass T ∧ ∀ (s : Set E) (a : HilbertBasis s ℂ E), traceNormIn a T ≤ ∑' i, c i := by
  have hle := fun i => leftModulus_diagonal_le_of_row T (b i) (b.orthonormal.norm_eq_one i)
    (hc i) (hr i)
  have hsum : Summable fun i => (inner ℂ (b i) (leftModulus T (b i))).re := by
    refine hs.of_nonneg_of_le (fun i => ?_) hle
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (CFC.sqrt_nonneg (T * star T))).re_inner_nonneg_right _
  refine ⟨(traceNormBasisIndependence E T _ _ b b).1.mpr hsum, fun s a => ?_⟩
  rw [← (traceNormBasisIndependence E T _ _ b a).2.2 hsum]
  exact hsum.tsum_le_tsum hle hs

end Row

variable {J : Type u} {E : J → Type v} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]

/-- Spectral bases with row weights summable both within and across labels. -/
structure SpectralRows (E : J → Type v) [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)] where
  index : J → Type w
  basis : ∀ j, HilbertBasis (index j) ℂ (E j)
  weight : ∀ j, index j → ℝ
  nonneg : ∀ j i, 0 ≤ weight j i
  rows : ∀ j, Summable (weight j)
  labels : Summable (fun j => ∑' i, weight j i)

namespace SpectralRows

variable (R : SpectralRows E) {X : Type*} [MeasureSpace X]
  {T : ∀ j, X → E j →L[ℂ] E j} {g : X → ℝ}

theorem traceNormEstimate (hdiag : ∀ j i, AEStronglyMeasurable (fun p =>
      inner ℂ (R.basis j i) (T j p (R.basis j i))) volume)
    (hg : ∀ p, 0 ≤ g p) (hi : Integrable g)
    (hr : ∀ j i p x, ‖inner ℂ (R.basis j i) (T j p x)‖ ≤ R.weight j i * g p * ‖x‖) :
    TraceNormEstimate T := by
  have h j p := traceNorm_le_of_rows (R.basis j) (T j p)
    (fun i => mul_nonneg (R.nonneg j i) (hg p)) ((R.rows j).mul_right (g p)) (fun i => hr j i p)
  refine ⟨fun j => ?_, fun j p => (h j p).1, fun j p => (∑' i, R.weight j i) * g p,
    fun j => hi.const_mul _, ?_, fun j => Filter.Eventually.of_forall fun p s a => ?_⟩
  · let s := Function.support (R.weight j)
    have : Countable s := (R.rows j).countable_support.to_subtype
    have he (p : X) : operatorTrace (T j p) = ∑' i : s,
        inner ℂ (R.basis j i.val) (T j p (R.basis j i.val)) := by
      rw [(operatorTraceBasis (E j) _ _ (R.basis j) (h j p).1).2, traceIn]
      symm
      refine tsum_subtype_eq_of_support_subset (s := s) (f := fun i =>
        inner ℂ (R.basis j i) (T j p (R.basis j i))) ?_
      intro i hne
      change R.weight j i ≠ 0
      intro hz
      apply hne
      apply norm_le_zero_iff.mp
      simpa only [hz, zero_mul] using hr j i p (R.basis j i)
    simp_rw [he]
    exact AEStronglyMeasurable.tsum fun i => hdiag j i.val
  · simp_rw [integral_const_mul]
    exact R.labels.mul_right _
  · simpa only [tsum_mul_right] using (h j p).2 s a

end SpectralRows
end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
