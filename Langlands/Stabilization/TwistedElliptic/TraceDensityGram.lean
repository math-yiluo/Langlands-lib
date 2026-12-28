import Langlands.Stabilization.TwistedElliptic.AdelicTransport

/-! # Trace pairings under simultaneous linear changes and conjugations -/

noncomputable section

open scoped Matrix

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable {K R : Type*} {d n m : ℕ}

section Ring

variable [CommRing R]

/-- The trace Gram matrix of an indexed family of square matrices. -/
def gramOf (X : Fin d → Matrix (Fin n) (Fin n) R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => (X i * X j).trace

/-- Form linear combinations using the columns of a coordinate matrix. -/
def combine (X : Fin d → Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin d) (Fin d) R)
    (i : Fin d) : Matrix (Fin n) (Fin n) R := ∑ j, Q j i • X j

theorem gramOf_combine (X : Fin d → Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin d) (Fin d) R) :
    gramOf (combine X Q) = Qᵀ * (gramOf X * Q) := by
  ext i j
  simp only [gramOf, Matrix.of_apply, combine]
  rw [Matrix.sum_mul]
  simp only [Matrix.trace_sum, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [Matrix.trace_smul]
  ring

theorem gramOf_combine_det (X : Fin d → Matrix (Fin n) (Fin n) R)
    (Q : Matrix (Fin d) (Fin d) R) :
    (gramOf (combine X Q)).det = Q.det ^ 2 * (gramOf X).det := by
  rw [gramOf_combine, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem gramOf_conjugate (X : Fin d → Matrix (Fin n) (Fin n) R)
    (A : (Matrix (Fin n) (Fin n) R)ˣ) :
    gramOf (fun i => A.val * X i * (A⁻¹).val) = gramOf X := by
  ext i j
  simp only [gramOf, Matrix.of_apply, mul_assoc, Units.inv_mul_cancel_left]
  rw [Matrix.trace_mul_comm]
  simp [mul_assoc]

end Ring

section Extension

variable [Field K] [CommRing R] [Algebra K R]

theorem map_gramOf (X : Fin d → Matrix (Fin n) (Fin n) K) :
    (algebraMap K R).mapMatrix (gramOf X) = gramOf (fun i => (algebraMap K R).mapMatrix (X i)) := by
  ext i j
  change algebraMap K R ((X i * X j).trace) = _
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_mul]
  rfl

/-- The two matrix families correspond after conjugation and a specified
linear change of coordinates over a scalar extension. -/
def RelatedBy (Q : Matrix (Fin d) (Fin d) R) (X Y : Fin d → Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ A : (Matrix (Fin n) (Fin n) R)ˣ, ∀ i,
    A.val * (algebraMap K R).mapMatrix (X i) * (A⁻¹).val =
      combine (fun j => (algebraMap K R).mapMatrix (Y j)) Q i

variable {Q : Matrix (Fin d) (Fin d) R} {X Y : Fin d → Matrix (Fin n) (Fin n) K}
  {X' Y' : Fin d → Matrix (Fin m) (Fin m) K}

theorem RelatedBy.det (h : RelatedBy Q X Y) :
    algebraMap K R (gramOf X).det = Q.det ^ 2 * algebraMap K R (gramOf Y).det := by
  obtain ⟨A, hA⟩ := h
  rw [RingHom.map_det, RingHom.map_det, map_gramOf, map_gramOf,
    ← gramOf_conjugate (fun i => (algebraMap K R).mapMatrix (X i)) A, funext hA,
    gramOf_combine_det]

theorem RelatedBy.cross_det [Nontrivial R] (h : RelatedBy Q X Y) (h' : RelatedBy Q X' Y') :
    (gramOf X).det * (gramOf Y').det = (gramOf X').det * (gramOf Y).det := by
  apply (algebraMap K R).injective
  rw [map_mul, map_mul, h.det, h'.det]
  ring

end Extension

section Charts

variable {B : Type*} [Group B] [TopologicalSpace B] [NontriviallyNormedField K]
  {S : Subgroup B} {M : B → Matrix (Fin n) (Fin n) K} (c : Chart S M d)

theorem Chart.gramOf_tangent : gramOf c.tangent = c.gram := rfl

theorem Chart.gramOf_det_linear (L : (Fin d → K) →ₗ[K] (Fin d → K)) :
    (gramOf (combine c.tangent (LinearMap.toMatrix' L))).det =
      LinearMap.det L ^ 2 * c.gram.det := by
  rw [gramOf_combine_det, LinearMap.det_toMatrix', c.gramOf_tangent]

end Charts

end Langlands.Stabilization.TwistedElliptic.TraceDensity
