import Langlands.Algebra.ReducedNormScalarExtension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Langlands.GroupScheme.Adjoint.CenterQuotientLinearAlgebra

/-!
# Polynomials in matching elements under a splitting chart

Let `A` be a central simple algebra over a field `F`, `K` a field extension of `F` and
`σ : K ⊗ A ≃ Mₙ(K)` a splitting chart. Let `r₀ ∈ Mₙ(F)` and `r₀' ∈ A` have the same (reduced)
characteristic polynomial. Then `σ(1 ⊗ r₀')` and the image of `r₀` in `Mₙ(K)` have the same
characteristic polynomial, and an invertible matrix conjugating the image of `r₀` to
`σ(1 ⊗ r₀')` conjugates the image of `P(r₀)` to `σ(1 ⊗ P(r₀'))` for every polynomial `P`.
-/

noncomputable section

set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace Langlands.TraceFormula

open Langlands.CentralSimple

section Conjugation

variable {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]

/-- Conjugation by a unit commutes with polynomial evaluation, written as `u⁻¹ m u`. This is
`Langlands.GroupScheme.CenterQuotient.aeval_units_conj` applied to the unit `u⁻¹`. -/
theorem aeval_units_inv_conj (u : Rˣ) (m : R) (P : F[X]) :
    aeval ((u⁻¹ : Rˣ).val * m * u.val) P = (u⁻¹ : Rˣ).val * aeval m P * u.val := by
  simpa only [inv_inv] using Langlands.GroupScheme.CenterQuotient.aeval_units_conj u⁻¹ m P

end Conjugation

section Chart

section General

variable {F K A : Type} [Field F] [CommRing K] [Algebra F K] [Ring A] [Algebra F A] {n : ℕ}
  (σ : K ⊗[F] A ≃ₐ[K] Matrix (Fin n) (Fin n) K)

/-- A splitting chart sends `1 ⊗ P(a)` to `P(σ(1 ⊗ a))`. -/
theorem chart_one_tmul_aeval (a : A) (P : F[X]) :
    σ (1 ⊗ₜ[F] aeval a P) = aeval (σ (1 ⊗ₜ[F] a)) P := by
  let ι : A →ₐ[F] Matrix (Fin n) (Fin n) K :=
    (σ.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight
  exact (aeval_algHom_apply ι a P).symm

/-- Extension of scalars of matrices commutes with polynomial evaluation. -/
theorem map_aeval_matrix (m : Matrix (Fin n) (Fin n) F) (P : F[X]) :
    (aeval m P).map (algebraMap F K) = aeval (m.map (algebraMap F K)) P :=
  (aeval_algHom_apply (AlgHom.mapMatrix (m := Fin n) (Algebra.ofId F K)) m P).symm

/-- A matrix conjugating the image of `r₀` to `σ(1 ⊗ r₀')` conjugates the image of `P(r₀)`
to `σ(1 ⊗ P(r₀'))`. -/
theorem conj_map_aeval_eq_chart (r₀ : Matrix (Fin n) (Fin n) F) (r₀' : A)
    (H : (Matrix (Fin n) (Fin n) K)ˣ)
    (hH : (H⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).val * r₀.map (algebraMap F K) * H.val =
      σ (1 ⊗ₜ[F] r₀')) (P : F[X]) :
    (H⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).val * (aeval r₀ P).map (algebraMap F K) * H.val =
      σ (1 ⊗ₜ[F] aeval r₀' P) := by
  rw [map_aeval_matrix, chart_one_tmul_aeval, ← hH, aeval_units_inv_conj]

end General

variable {F K A : Type} [Field F] [Field K] [Algebra F K] [Ring A] [Algebra F A] {n : ℕ}
  (σ : K ⊗[F] A ≃ₐ[K] Matrix (Fin n) (Fin n) K)
  [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]

/-- Under a splitting chart an element whose reduced characteristic polynomial is the
characteristic polynomial of a rational matrix has the characteristic polynomial of the image
of that matrix. -/
theorem charpoly_chart_one_tmul (r₀ : Matrix (Fin n) (Fin n) F) (r₀' : A)
    (hchar : r₀.charpoly = reducedCharpoly F A r₀') :
    (σ (1 ⊗ₜ[F] r₀')).charpoly = (r₀.map (algebraMap F K)).charpoly := by
  let A₀ : CSA F := { toAlgCat := AlgCat.of F A }
  have h : (reducedCharpoly F A₀ r₀').map (algebraMap F K) = (σ (1 ⊗ₜ[F] r₀')).charpoly :=
    reducedCharpoly_map_chart_fintype A₀ σ r₀'
  rw [← h, Matrix.charpoly_map]
  exact congrArg (Polynomial.map (algebraMap F K)) hchar.symm

end Chart

end Langlands.TraceFormula
