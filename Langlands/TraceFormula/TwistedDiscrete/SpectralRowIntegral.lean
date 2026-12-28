import Langlands.TraceFormula.TwistedDiscrete.SpectralRows
import Langlands.Analysis.TraceNormBoundsProof

/-! # Trace and weak integration under summable spectral row estimates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete.SpectralRows

universe u v w r

variable {J : Type u} {E : J → Type v} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
  {A : Type r} [MeasureSpace A]

/-- A single integrable majorant for all rows, up to their spectral weights.
Only scalar measurability on the diagonal is required. -/
structure Bound (R : SpectralRows.{u,v,w} E) (T : ∀ j, A → E j →L[ℂ] E j) (g : A → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ g p
  integrable : Integrable g
  diagonal : ∀ j i, AEStronglyMeasurable (fun p =>
    inner ℂ (R.basis j i) (T j p (R.basis j i))) volume
  row : ∀ j i p x, ‖inner ℂ (R.basis j i) (T j p x)‖ ≤ R.weight j i * g p * ‖x‖

variable {R : SpectralRows.{u,v,w} E} {T : ∀ j, A → E j →L[ℂ] E j} {g : A → ℝ}
  (h : R.Bound T g)

include h in
theorem Bound.estimate : TraceNormEstimate T :=
  R.traceNormEstimate h.diagonal h.nonneg h.integrable h.row

include h in
theorem Bound.absolute : AbsoluteTraces (fun j p => operatorTrace (T j p)) :=
  h.estimate.absolute traceNormBounds

include h in
/-- Pointwise control in every basis, including exceptional frequencies. -/
theorem Bound.pointwise (j : J) (p : A) (s : Set (E j)) (b : HilbertBasis s ℂ (E j)) :
    traceNormIn b (T j p) ≤ (∑' i, R.weight j i) * g p := by
  rw [← tsum_mul_right]
  exact (traceNorm_le_of_rows (R.basis j) (T j p)
    (fun i => mul_nonneg (R.nonneg j i) (h.nonneg p)) ((R.rows j).mul_right (g p))
    (fun i => h.row j i p)).2 s b

private theorem supported_trace (j : J) (Z : E j →L[ℂ] E j) (ht : IsTraceClass Z)
    (C : ℝ) (hb : ∀ i x, ‖inner ℂ (R.basis j i) (Z x)‖ ≤ R.weight j i * C * ‖x‖) :
    operatorTrace Z = ∑' i : Function.support (R.weight j),
      inner ℂ (R.basis j i.val) (Z (R.basis j i.val)) := by
  rw [(operatorTraceBasis (E j) Z _ (R.basis j) ht).2, traceIn]
  symm
  refine tsum_subtype_eq_of_support_subset (s := Function.support (R.weight j))
    (f := fun i => inner ℂ (R.basis j i) (Z (R.basis j i))) ?_
  intro i hi
  change R.weight j i ≠ 0
  intro hz
  apply hi
  apply norm_le_zero_iff.mp
  simpa only [hz, zero_mul] using hb i (R.basis j i)

include h in
/-- Pass a unimodular weighted weak integral through the trace. The integral
operator is trace class with the integrated row bound. No countability of the
whole Hilbert basis or operator-valued measurability is assumed. -/
theorem Bound.weakIntegral (j : J) (φ : A → ℂ) (hm : AEStronglyMeasurable φ volume)
    (hn : ∀ p, ‖φ p‖ = 1) (Z : E j →L[ℂ] E j)
    (he : ∀ i x, inner ℂ (R.basis j i) (Z x) =
      ∫ p, φ p * inner ℂ (R.basis j i) (T j p x)) :
    IsTraceClass Z ∧
      (∀ (s : Set (E j)) (b : HilbertBasis s ℂ (E j)),
        traceNormIn b Z ≤ (∑' i, R.weight j i) * ∫ p, g p) ∧
      (∫ p, φ p * operatorTrace (T j p)) = operatorTrace Z := by
  have hb (i : R.index j) (x : E j) : ‖inner ℂ (R.basis j i) (Z x)‖ ≤
      R.weight j i * (∫ p, g p) * ‖x‖ := by
    rw [he, ← integral_const_mul, ← integral_mul_const]
    apply norm_integral_le_of_norm_le ((h.integrable.const_mul _).mul_const _)
    exact Filter.Eventually.of_forall fun p => by
      rw [norm_mul, hn, one_mul]
      exact h.row j i p x
  obtain ⟨ht, hle⟩ := traceNorm_le_of_rows (R.basis j) Z
    (fun i => mul_nonneg (R.nonneg j i) (integral_nonneg h.nonneg))
    ((R.rows j).mul_right (∫ p, g p)) hb
  refine ⟨ht, fun s b => by rw [← tsum_mul_right]; exact hle s b, ?_⟩
  let I := Function.support (R.weight j)
  have : Countable I := (R.rows j).countable_support.to_subtype
  have hdiag (i : I) (p : A) :
      ‖φ p * inner ℂ (R.basis j i.val) (T j p (R.basis j i.val))‖ ≤ R.weight j i.val * g p := by
    rw [norm_mul, hn, one_mul]
    simpa only [(R.basis j).orthonormal.norm_eq_one, mul_one] using
      h.row j i.val p (R.basis j i.val)
  have hi (i : I) : Integrable (fun p =>
      φ p * inner ℂ (R.basis j i.val) (T j p (R.basis j i.val))) :=
    (h.integrable.const_mul _).mono' (hm.mul (h.diagonal j i.val))
      (Filter.Eventually.of_forall (hdiag i))
  have hp (p : A) := supported_trace (R := R) j (T j p) (h.estimate.2.1 j p)
    (g p) (fun i => h.row j i p)
  rw [supported_trace (R := R) j Z ht _ hb]
  simp_rw [hp, ← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm hi ?_]
  · exact tsum_congr fun i => (he i.val (R.basis j i.val)).symm
  · have hs : Summable (fun i : I => R.weight j i.val) := (R.rows j).subtype I
    refine (hs.mul_right (∫ p, g p)).of_nonneg_of_le
      (fun i => integral_nonneg fun _ => norm_nonneg _) fun i => ?_
    rw [← integral_const_mul]
    exact integral_mono (hi i).norm (h.integrable.const_mul _) (hdiag i)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete.SpectralRows
