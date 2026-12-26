import Langlands.Stabilization.StandardModel.TensorBlocks
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Duality of the rectangular and square matrix representations -/

noncomputable section
set_option autoImplicit false
open scoped Matrix

namespace Langlands.Stabilization.StandardModel
open TensorBlocks

universe u v

namespace TensorDuality

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]

/-- Matrix of the tensor pairing in the two given systems of dual coordinates. -/
def pair (P : Matrix I I ℂ) (Q : Matrix J J ℂ) : LinearMap.BilinForm ℂ (Matrix I J ℂ) where
  toFun X :=
    { toFun Y := (Xᵀ * (P * Y * Qᵀ)).trace
      map_add' Y Z := by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' c Y := by simp }
  map_add' X Z := by ext Y; simp [Matrix.add_mul]
  map_smul' c X := by ext Y; simp

end TensorDuality

open TensorDuality

/-- Pullback, interchange of factors, exchange of arguments and nondegeneracy,
including restriction to the transpose eigenspaces. -/
def TensorDualityStatement : Prop :=
  (∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J]
    (P : Matrix I I ℂ) (Q : Matrix J J ℂ),
    (∀ (A C : Matrix I I ℂ) (B D : Matrix J J ℂ) (X Y : Matrix I J ℂ),
      pair P Q (A * X * Bᵀ) (C * Y * Dᵀ) = pair (Aᵀ * P * C) (Bᵀ * Q * D) X Y) ∧
    (∀ X Y, pair P Q X Y = pair Q P Xᵀ Yᵀ) ∧
    (∀ X Y, pair P Q X Y = pair Pᵀ Qᵀ Y X) ∧
    (∀ (c d : ℂ) X Y, pair (c • P) (d • Q) X Y = (c*d) * pair P Q X Y) ∧
    (∀ ε ε' : ℂ, Pᵀ = ε • P → Qᵀ = ε' • Q →
      ∀ X Y, pair P Q Y X = (ε*ε') * pair P Q X Y)) ∧
  (∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : (Matrix I I ℂ)ˣ) (Q : (Matrix J J ℂ)ˣ), (pair P.val Q.val).Nondegenerate) ∧
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P : (Matrix I I ℂ)ˣ) (η : ℂ), η * η = 1 →
    ((pair P.val P.val).restrict (Signed I η)).Nondegenerate

end Langlands.Stabilization.StandardModel
