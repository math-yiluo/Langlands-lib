import Langlands.Stabilization.StandardModel.MatrixInterpolation
import Langlands.Stabilization.StandardModel.MatrixLocus
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Determinant tests for products of eigenvalues -/

noncomputable section
open scoped Classical Matrix
namespace Langlands.Stabilization.StandardModel.TensorTests

open Endoscopy.Parameter MvPolynomial

variable {n r : ℕ}

abbrev Index (r n : ℕ) := Fin r → Fin n

def tensor (x : ComplexGL n) (b : Fin r → Bool) : Matrix (Index r n) (Index r n) ℂ :=
  Matrix.of fun i j => ∏ t, matrixCoords x (b t,i t,j t)

def test (n : ℕ) (b : Fin r → Bool) (ζ : ℂ) : MvPolynomial (Bool × Fin n × Fin n) ℂ :=
  let T : Matrix (Index r n) (Index r n) (MvPolynomial (Bool × Fin n × Fin n) ℂ) :=
    Matrix.of fun i j => ∏ t, X (b t,i t,j t)
  (T - (C ζ : MvPolynomial (Bool × Fin n × Fin n) ℂ) • 1).det

theorem value (x : ComplexGL n) (b : Fin r → Bool) (ζ : ℂ) :
    eval (matrixCoords x) (test n b ζ) = (tensor x b - ζ • 1).det := by
  simp only [test]
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;>
    simp [tensor, RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      h, map_prod]

theorem tensor_one (b : Fin r → Bool) : tensor (1 : ComplexGL n) b = 1 := by
  ext i j
  simp only [tensor, Matrix.of_apply, matrixCoords, inv_one, ite_self, Units.val_one,
    Matrix.one_apply]
  split_ifs with h
  · subst j
    simp
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)

theorem nonvanishing (n : ℕ) (b : Fin r → Bool) {ζ : ℂ} (h : ζ ≠ 1) :
    eval (matrixCoords (1 : ComplexGL n)) (test n b ζ) ≠ 0 := by
  rw [value, tensor_one, ← one_smul ℂ (1 : Matrix (Index r n) (Index r n) ℂ),
    smul_smul, mul_one, ← sub_smul, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ (sub_ne_zero.mpr h.symm)

private theorem action (x : ComplexGL n) (b : Fin r → Bool) (v : Fin r → Fin n → ℂ)
    (i : Index r n) :
    (tensor x b *ᵥ (fun j => ∏ t, v t (j t))) i =
      ∏ t, ((if b t then x else x⁻¹).val *ᵥ v t) (i t) := by
  simp only [Matrix.mulVec, dotProduct, tensor, Matrix.of_apply, matrixCoords]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem vanishing (x : ComplexGL n) (b : Fin r → Bool) (a : Fin r → ℂ)
    (h : ∀ t, Module.End.HasEigenvalue (if b t then x else x⁻¹).val.toLin' (a t)) :
    eval (matrixCoords x) (test n b (∏ t, a t)) = 0 := by
  choose v hv using fun t => (h t).exists_hasEigenvector
  let w : Index r n → ℂ := fun j => ∏ t, v t (j t)
  have hw : w ≠ 0 := by
    choose j hj using fun t => Function.ne_iff.mp (hv t).2
    exact Function.ne_iff.mpr ⟨j, Finset.prod_ne_zero_iff.mpr (fun t _ => hj t)⟩
  rw [value, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  ext i
  rw [action]
  have he (t) : (if b t then x else x⁻¹).val *ᵥ v t = a t • v t :=
    (hv t).apply_eq_smul
  simp only [he, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, w]

end Langlands.Stabilization.StandardModel.TensorTests
