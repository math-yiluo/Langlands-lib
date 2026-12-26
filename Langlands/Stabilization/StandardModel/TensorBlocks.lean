import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic

/-! # The first block decomposition of the tensor coordinates -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Stabilization.StandardModel

universe u v

namespace TensorBlocks

/-- The transpose eigenspace of sign `η`. -/
abbrev Signed (U : Type*) (η : ℂ) :=
  Module.End.eigenspace (Matrix.transposeLinearEquiv U U ℂ ℂ).toLinearMap η

variable {I : Type u} (V : I → Type v)

abbrev Total := Matrix (Σ i, V i) (Σ i, V i) ℂ

abbrev Pieces := (i j : I) → Matrix (V i) (V j) ℂ

/-- Coordinates on a symmetric or alternating square of the direct sum. -/
abbrev Upper [LinearOrder I] (η : ℂ) :=
  ((i : I) → ↥(Signed (V i) η)) × ((p : {q : I × I // q.1 < q.2}) → Matrix (V p.val.1) (V p.val.2) ℂ)

/-- Restriction to one pair of summands. -/
def part (X : Total V) (i j : I) : Matrix (V i) (V j) ℂ :=
  X.submatrix (Sigma.mk i) (Sigma.mk j)

end TensorBlocks

open TensorBlocks

/-- Tensor coordinates along a direct sum. The full space uses ordered pairs.
For either transpose sign the upper blocks and signed diagonal blocks suffice. -/
def TensorBlocksStatement : Prop := ∀ (I : Type u) [LinearOrder I] [Fintype I]
    (V : I → Type v) [∀ i, Fintype (V i)],
  (∃ e : Total V ≃ₗ[ℂ] Pieces V, ∀ X i j, e X i j = part V X i j) ∧
  (∀ (A B : ∀ i, Matrix (V i) (V i) ℂ) (X : Total V) (η : ℂ) (i j : I),
    part V (Matrix.blockDiagonal' A * X * (Matrix.blockDiagonal' B)ᵀ) i j =
      A i * part V X i j * (B j)ᵀ ∧
    part V (Matrix.blockDiagonal' A * (η • Xᵀ) * (Matrix.blockDiagonal' B)ᵀ) i j =
      A i * (η • (part V X j i)ᵀ) * (B j)ᵀ) ∧
  ∀ η : ℂ, η * η = 1 →
    (∃ e : Signed (Σ i, V i) η ≃ₗ[ℂ] Upper V η, ∀ X,
      (∀ i, ((e X).1 i).val = part V X.val i i) ∧
      (∀ i j h, (e X).2 ⟨(i,j), h⟩ = part V X.val i j)) ∧
    ∀ (A : ∀ i, Matrix (V i) (V i) ℂ) (X : Total V), X ∈ Signed (Σ i, V i) η →
      Matrix.blockDiagonal' A * X * (Matrix.blockDiagonal' A)ᵀ ∈ Signed (Σ i, V i) η

end Langlands.Stabilization.StandardModel
