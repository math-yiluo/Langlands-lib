import Langlands.Stabilization.StandardModel.ArthurTensor

/-! # Plane powers in the standard representations -/

noncomputable section
set_option autoImplicit false
open scoped Classical Kronecker Matrix

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter ArthurPower ArthurTensor

namespace ArthurStandard

universe u v

variable {I : Type u} {J : Type v} {m n : ℕ}

/-- Matrix coordinates for the two tensor legs, before decomposing the plane powers. -/
abbrev Full (I J : Type*) (m n : ℕ) :=
  Matrix (I × Fin (m+1)) (J × Fin (n+1)) ℂ

abbrev Slots (m n : ℕ) := Fin (min m n + 1)

abbrev Parts (I J : Type*) (m n : ℕ) :=
  (j : Slots m n) → Matrix I J (Space (degree m n j))

abbrev plane (m : ℕ) (g : SL₂) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ := (rep m g).val

/-- Action on the matrix of coefficients of one plane power. -/
def onPart [Fintype I] [Fintype J] (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (g : SL₂) (x : Matrix I J (Space m)) : Matrix I J (Space m) :=
  Matrix.of fun a b => ∑ c, ∑ d, (A a c * B b d) • act m g (x c d)

/-- Change of coordinates for all pairs of coefficient matrices and the simultaneous
plane action. -/
def Compatible [Fintype I] [Fintype J] (e : Parts I J m n ≃ₗ[ℂ] Full I J m n) : Prop :=
  ∀ (A : Matrix I I ℂ) (B : Matrix J J ℂ) (g : SL₂) (x : Parts I J m n),
    e (fun j => onPart A B g (x j)) =
      (A ⊗ₖ plane m g) * e x * (B ⊗ₖ plane n g)ᵀ

/-- Restriction to the two transpose eigenspaces and the signed interchange
appearing in tensor induction. -/
def Diagonal [Fintype I] (e : Parts I I m m ≃ₗ[ℂ] Full I I m m) : Prop :=
  (∀ (η : ℂ) (x : Parts I I m m), (e x)ᵀ = η • e x ↔
    ∀ j, (x j)ᵀ = (η * (-1 : ℂ) ^ j.val) • x j) ∧
  ∀ (A B : Matrix I I ℂ) (g : SL₂) (η : ℂ) (x : Parts I I m m),
    e (fun j => onPart A B g ((η * (-1 : ℂ) ^ j.val) • (x j)ᵀ)) =
      (A ⊗ₖ plane m g) * (η • (e x)ᵀ) * (B ⊗ₖ plane m g)ᵀ

end ArthurStandard

open ArthurStandard

universe u v

/-- The split tensor, symmetric and alternating squares, and signed tensor interchange
all respect the plane decomposition with the indicated signs. -/
def ArthurStandardStatement : Prop := ArthurPowerStatement → ArthurTensorStatement →
  (∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (m n : ℕ),
    ∃ e : Parts I J m n ≃ₗ[ℂ] Full I J m n, Compatible e) ∧
  ∀ (I : Type u) [Fintype I] (m : ℕ),
    ∃ e : Parts I I m m ≃ₗ[ℂ] Full I I m m, Compatible e ∧ Diagonal e

end Langlands.Stabilization.StandardModel
