import Langlands.Stabilization.StandardModel.TensorBlocks
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Separating the multiplicity factors of the tensor blocks -/

noncomputable section
set_option autoImplicit false
open scoped Matrix Kronecker TensorProduct

namespace Langlands.Stabilization.StandardModel

open TensorBlocks

universe u v w z

namespace MultiplicityTensors

abbrev Mat (U : Type*) := Matrix U U ℂ

/-- Separate the multiplicity space before taking the signed interchange. -/
abbrev Full (U I : Type*) :=
  (↥(Signed U 1) ⊗[ℂ] Mat I) × (↥(Signed U (-1)) ⊗[ℂ] Mat I)

/-- The product of the signs in each term is `η`. -/
abbrev Squares (U I : Type*) (η : ℂ) :=
  (↥(Signed U 1) ⊗[ℂ] ↥(Signed I η)) × (↥(Signed U (-1)) ⊗[ℂ] ↥(Signed I (-η)))

end MultiplicityTensors

open MultiplicityTensors

/-- Matrix realization of the rectangular tensor product and the two square
splittings. The first tensor factor carries the multiplicity action. -/
def MultiplicityTensorsStatement : Prop :=
  (∀ (U : Type u) (V : Type v) (I : Type w) (J : Type z)
    [Fintype U] [Fintype V] [Fintype I] [Fintype J],
    (∃ e : Matrix U V ℂ ⊗[ℂ] Matrix I J ℂ ≃ₗ[ℂ] Matrix (U × I) (V × J) ℂ,
      ∀ X Y, e (X ⊗ₜ[ℂ] Y) = X ⊗ₖ Y) ∧
    ∀ (A : Mat U) (B : Mat V) (C : Mat I) (D : Mat J) (X : Matrix U V ℂ) (Y : Matrix I J ℂ),
      (A ⊗ₖ C) * (X ⊗ₖ Y) * (B ⊗ₖ D)ᵀ = (A * X * Bᵀ) ⊗ₖ (C * Y * Dᵀ)) ∧
  ∀ (U : Type u) (I : Type w) [Fintype U] [Fintype I],
    (∃ e : Full U I ≃ₗ[ℂ] Mat (U × I),
      (∀ (X : Signed U 1) (Y : Mat I), e (X ⊗ₜ[ℂ] Y, 0) = X.val ⊗ₖ Y) ∧
      (∀ (X : Signed U (-1)) (Y : Mat I), e (0, X ⊗ₜ[ℂ] Y) = X.val ⊗ₖ Y)) ∧
    (∀ (δ η : ℂ) (X : Signed U δ) (Y : Mat I),
      η • (X.val ⊗ₖ Y)ᵀ = X.val ⊗ₖ ((η * δ) • Yᵀ)) ∧
    ∀ η : ℂ, η * η = 1 → ∃ e : Squares U I η ≃ₗ[ℂ] ↥(Signed (U × I) η),
      (∀ (X : Signed U 1) (Y : Signed I η), (e (X ⊗ₜ[ℂ] Y, 0)).val = X.val ⊗ₖ Y.val) ∧
      (∀ (X : Signed U (-1)) (Y : Signed I (-η)), (e (0, X ⊗ₜ[ℂ] Y)).val = X.val ⊗ₖ Y.val)

end Langlands.Stabilization.StandardModel
