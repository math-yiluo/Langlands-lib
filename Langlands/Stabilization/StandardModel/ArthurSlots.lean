import Langlands.Stabilization.StandardModel.ArthurStandard
import Langlands.Stabilization.StandardModel.TensorBlocks
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Tensor factors after splitting the Arthur plane powers -/

noncomputable section
set_option autoImplicit false
open scoped Classical Kronecker Matrix TensorProduct
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter ArthurPower ArthurTensor ArthurStandard TensorBlocks

namespace ArthurSlots

abbrev Mat (I J : Type) := Matrix I J ℂ
abbrev Tensors (V : Type) [AddCommGroup V] [Module ℂ V] (m n : ℕ) :=
  (j : Slots m n) → V ⊗[ℂ] Space (degree m n j)

abbrev Squares (I : Type) (η : ℂ) (m : ℕ) :=
  (j : Slots m m) → ↥(Signed I (η * (-1 : ℂ) ^ j.val)) ⊗[ℂ] Space (degree m m j)

variable {I J : Type} {m n : ℕ}

/-- A pure tensor in the summand indexed by `j`. -/
def slot {V : Type} [AddCommGroup V] [Module ℂ V] (j : Slots m n)
    (X : V) (v : Space (degree m n j)) : Tensors V m n := Pi.single j (X ⊗ₜ[ℂ] v)

/-- Action on each standard matrix tensor the corresponding plane power. -/
def Rectangle [Fintype I] [Fintype J] (e : Tensors (Mat I J) m n ≃ₗ[ℂ] Full I J m n) : Prop :=
  ∀ (j : Slots m n) (X : Mat I J) (v : Space (degree m n j))
    (A : Mat I I) (B : Mat J J) (g : SL₂),
    e (slot j (A * X * Bᵀ) (act _ g v)) = (A ⊗ₖ plane m g) * e (slot j X v) * (B ⊗ₖ plane n g)ᵀ

/-- Coordinates for the pair of opposite rectangles. On the second leg use
transpose to return to the same order of the plane powers. -/
def Opposite (e : Tensors (Mat I J) m n ≃ₗ[ℂ] Full I J m n) : Prop :=
  ∃ f : Tensors (Mat I J × Mat J I) m n ≃ₗ[ℂ] Full I J m n × Full J I n m,
    ∀ (j : Slots m n) (X : Mat I J) (Y : Mat J I) (v : Space (degree m n j)),
      f (slot j (X,Y) v) = (e (slot j X v), (e (slot j Yᵀ v))ᵀ)

/-- Both kinds of diagonal actions. The same coordinates implement the signed
interchange and identify each signed square with a product of actual tensors. -/
def Square [Fintype I] (e : Tensors (Mat I I) m m ≃ₗ[ℂ] Full I I m m) : Prop :=
  ∀ η : ℂ,
    (∀ (j : Slots m m) (X : Mat I I) (v : Space (degree m m j))
      (A B : Mat I I) (g : SL₂),
      e (slot j (A * ((η * (-1 : ℂ) ^ j.val) • Xᵀ) * Bᵀ) (act _ g v)) =
        (A ⊗ₖ plane m g) * (η • (e (slot j X v))ᵀ) * (B ⊗ₖ plane m g)ᵀ) ∧
    ∃ f : Squares I η m ≃ₗ[ℂ] ↥(Signed (I × Fin (m+1)) η),
      ∀ (j : Slots m m) (X : Signed I (η * (-1 : ℂ) ^ j.val)) (v : Space (degree m m j)),
        (f (Pi.single j (X ⊗ₜ[ℂ] v))).val = e (slot j X.val v)

end ArthurSlots
open ArthurSlots

/-- Tensor-product versions of the two plane splittings, with opposite blocks
and the restrictions to the signed square actions. -/
def ArthurSlotsStatement : Prop := ArthurStandardStatement.{0,0} → ArthurPowerStatement →
  ArthurTensorStatement →
  (∀ (I J : Type) [Fintype I] [Fintype J] (m n : ℕ),
    ∃ e : Tensors (Mat I J) m n ≃ₗ[ℂ] Full I J m n, Rectangle e ∧ Opposite e) ∧
  ∀ (I : Type) [Fintype I] (m : ℕ),
    ∃ e : Tensors (Mat I I) m m ≃ₗ[ℂ] Full I I m m, Rectangle e ∧ Square e

end Langlands.Stabilization.StandardModel
