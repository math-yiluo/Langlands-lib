import Langlands.Stabilization.TwistedElliptic.TraceDensityGram
import Langlands.Stabilization.TwistedElliptic.SpecialTransport

/-! # Trace ratios in coordinates adapted to a common kernel -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable {K R : Type*} {k d n m : ℕ}

/-- On a pair of bases with the same first `k` kernel vectors, the lifts
of quotient vectors can differ by arbitrary kernel vectors. -/
def kernelBlock [CommRing R] (A : Matrix (Fin k) (Fin d) R) (Q : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (k + d)) (Fin (k + d)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 A 0 Q)

theorem det_kernelBlock [CommRing R] (A : Matrix (Fin k) (Fin d) R) (Q : Matrix (Fin d) (Fin d) R) :
    (kernelBlock A Q).det = Q.det := by
  rw [kernelBlock, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

section Extension

variable [Field K] [CommRing R] [Algebra K R]
  {A : Matrix (Fin k) (Fin d) R} {Q : Matrix (Fin d) (Fin d) R}
  {X Y : Fin (k + d) → Matrix (Fin n) (Fin n) K}
  {U V : Fin d → Matrix (Fin m) (Fin m) K}

/-- For matrices pulled back from the quotient, the kernel terms of the
linear combination disappear, leaving exactly the quotient block. -/
theorem RelatedBy.quotient (h : RelatedBy (kernelBlock A Q) X Y)
    (hz : ∀ i : Fin k, Y (finSumFinEquiv (Sum.inl i)) = 0) :
    RelatedBy Q (fun j => X (finSumFinEquiv (Sum.inr j)))
      (fun j => Y (finSumFinEquiv (Sum.inr j))) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun j => ?_⟩
  rw [hB, combine, ← Equiv.sum_comp (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k + d)),
    Fintype.sum_sum_type]
  simp only [hz, map_zero, smul_zero, Finset.sum_const_zero, zero_add]
  unfold combine
  apply Finset.sum_congr rfl
  intro i _
  simp only [kernelBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₂₂]

/-- The two Gram determinants change by the same square even when the
parameter dimensions and the two matrix sizes differ. -/
theorem RelatedBy.cross_kernelBlock [Nontrivial R] (h : RelatedBy (kernelBlock A Q) X Y)
    (h' : RelatedBy Q U V) :
    (gramOf X).det * (gramOf V).det = (gramOf U).det * (gramOf Y).det := by
  apply (algebraMap K R).injective
  rw [map_mul, map_mul, h.det, h'.det, det_kernelBlock]
  ring

end Extension

section Charts

variable [NontriviallyNormedField K] [CommRing R] [Algebra K R] [Nontrivial R]
  {B C D E : Type*} [Group B] [Group C] [Group D] [Group E]
  [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace E]
  {S : Subgroup B} {T : Subgroup C} {L : Subgroup D} {H : Subgroup E}
  {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin n) (Fin n) K}
  {P : D → Matrix (Fin m) (Fin m) K} {W : E → Matrix (Fin m) (Fin m) K}
  {A : Matrix (Fin k) (Fin d) R} {Q : Matrix (Fin d) (Fin d) R}
  {c : Chart S M (k + d)} {e : Chart T N (k + d)} {a : Chart L P d} {b : Chart H W d}

theorem Chart.density_mul_of_kernelBlock (h : RelatedBy (kernelBlock A Q) c.tangent e.tangent)
    (h' : RelatedBy Q a.tangent b.tangent) (p : ℕ) :
    c.density p * b.density p = a.density p * e.density p := by
  have heq : c.gram.det * b.gram.det = a.gram.det * e.gram.det := h.cross_kernelBlock h'
  have hm := congrArg (fun z : K => Real.sqrt (‖z‖ ^ p)) heq
  simp only [norm_mul, mul_pow, Real.sqrt_mul (pow_nonneg (norm_nonneg c.gram.det) p),
    Real.sqrt_mul (pow_nonneg (norm_nonneg a.gram.det) p)] at hm
  exact hm

/-- The trace factor on the total group is the product of the factor on
the quotient and the comparison from an intermediate chart to its image. -/
theorem Chart.factor_of_kernelBlock (h : RelatedBy (kernelBlock A Q) c.tangent e.tangent)
    (h' : RelatedBy Q a.tangent b.tangent) (he : e.gram.det ≠ 0) (hb : b.gram.det ≠ 0)
    (p : ℕ) (z : ℝ) (hz : 0 < z) :
    c.density p / e.density p = (a.density p / z) * (z / b.density p) := by
  rw [div_mul_div_cancel₀ hz.ne', div_eq_div_iff (e.density_pos p he).ne' (b.density_pos p hb).ne']
  exact Chart.density_mul_of_kernelBlock h h' p

end Charts
end Langlands.Stabilization.TwistedElliptic.TraceDensity
