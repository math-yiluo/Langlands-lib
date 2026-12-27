import Langlands.Stabilization.StandardModel.ArthurSlots
import Langlands.Stabilization.StandardModel.MultiplicityTensors

/-! # Standard factors of tensor blocks with multiplicities -/

noncomputable section
set_option autoImplicit false
open scoped Classical Kronecker Matrix TensorProduct
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter ArthurPower ArthurTensor ArthurStandard TensorBlocks ArthurSlots
namespace StandardBlocks

abbrev Leg (U I : Type) (m : ℕ) := U × I × Fin (m+1)

abbrev Triple (L R : Type) [AddCommGroup L] [Module ℂ L] [AddCommGroup R] [Module ℂ R]
    (m n : ℕ) := (j : Slots m n) → L ⊗[ℂ] (R ⊗[ℂ] Space (degree m n j))

abbrev Single (U V I J : Type) (m n : ℕ) := Triple (Mat U V) (Mat I J) m n
abbrev Double (U V I J : Type) (m n : ℕ) := Triple (Mat U V) (Mat I J × Mat J I) m n

abbrev Mixed (U I : Type) (m : ℕ) :=
  Triple ↥(Signed U 1) (Mat I I) m m × Triple ↥(Signed U (-1)) (Mat I I) m m

abbrev Parity (U I : Type) (m : ℕ) (δ η : ℂ) :=
  (j : Slots m m) → ↥(Signed U δ) ⊗[ℂ]
    (↥(Signed I (η * (-1 : ℂ) ^ j.val)) ⊗[ℂ] Space (degree m m j))

abbrev Pure (U I : Type) (m : ℕ) (η : ℂ) := Parity U I m 1 η × Parity U I m (-1) (-η)

variable {U V I J : Type} {m n : ℕ}

abbrev Coordinates (I J : Type) (m n : ℕ) := Tensors (Mat I J) m n ≃ₗ[ℂ] Full I J m n

/-- A single rectangular block and a pair of opposite blocks. -/
def Rectangles (U V : Type) (e : Coordinates I J m n) : Prop :=
  (∃ f : Single U V I J m n ≃ₗ[ℂ] Mat (Leg U I m) (Leg V J n),
    ∀ (j : Slots m n) (X : Mat U V) (Y : Mat I J) (v : Space (degree m n j)),
      f (Pi.single j (X ⊗ₜ[ℂ] (Y ⊗ₜ[ℂ] v))) = X ⊗ₖ e (slot j Y v)) ∧
  ∃ f : Double U V I J m n ≃ₗ[ℂ]
        Mat (Leg U I m) (Leg V J n) × Mat (Leg V J n) (Leg U I m),
    ∀ (j : Slots m n) (X : Mat U V) (Y : Mat I J) (Z : Mat J I) (v : Space (degree m n j)),
      f (Pi.single j (X ⊗ₜ[ℂ] ((Y,Z) ⊗ₜ[ℂ] v))) =
        (X ⊗ₖ e (slot j Y v), Xᵀ ⊗ₖ (e (slot j Zᵀ v))ᵀ)

/-- The unitary diagonal and the two signed classical diagonals. -/
def Diagonals (U : Type) (e : Coordinates I I m m) : Prop :=
  (∃ f : Mixed U I m ≃ₗ[ℂ] Mat (Leg U I m) (Leg U I m),
    (∀ (j : Slots m m) (X : Signed U 1) (Y : Mat I I) (v : Space (degree m m j)),
      f (Pi.single j (X ⊗ₜ[ℂ] (Y ⊗ₜ[ℂ] v)), 0) = X.val ⊗ₖ e (slot j Y v)) ∧
    (∀ (j : Slots m m) (X : Signed U (-1)) (Y : Mat I I) (v : Space (degree m m j)),
      f (0, Pi.single j (X ⊗ₜ[ℂ] (Y ⊗ₜ[ℂ] v))) = X.val ⊗ₖ e (slot j Y v))) ∧
  ∀ η : ℂ, η * η = 1 → ∃ f : Pure U I m η ≃ₗ[ℂ] ↥(Signed (Leg U I m) η),
    (∀ (j : Slots m m) (X : Signed U 1) (Y : Signed I (η * (-1 : ℂ) ^ j.val))
      (v : Space (degree m m j)),
      (f (Pi.single j (X ⊗ₜ[ℂ] (Y ⊗ₜ[ℂ] v)), 0)).val = X.val ⊗ₖ e (slot j Y.val v)) ∧
    (∀ (j : Slots m m) (X : Signed U (-1)) (Y : Signed I (-η * (-1 : ℂ) ^ j.val))
      (v : Space (degree m m j)),
      (f (0, Pi.single j (X ⊗ₜ[ℂ] (Y ⊗ₜ[ℂ] v)))).val = X.val ⊗ₖ e (slot j Y.val v))

/-- Action on pure tensors in either orientation of a rectangular block. -/
def Ordinary (U V : Type) [Fintype U] [Fintype V] [Fintype I] [Fintype J]
    (e : Coordinates I J m n) : Prop :=
  ∀ (A : Mat U U) (B : Mat V V) (C : Mat I I) (D : Mat J J) (g : SL₂)
    (j : Slots m n) (X : Mat U V) (Y : Mat I J) (v : Space (degree m n j)),
    (A ⊗ₖ (C ⊗ₖ plane m g)) * (X ⊗ₖ e (slot j Y v)) * (B ⊗ₖ (D ⊗ₖ plane n g))ᵀ =
      (A * X * Bᵀ) ⊗ₖ e (slot j (C * Y * Dᵀ) (act _ g v))

def pairVec (e : Coordinates I J m n) (j : Slots m n) (X : Mat U V)
    (p : Mat I J × Mat J I) (v : Space (degree m n j)) :
    Mat (Leg U I m) (Leg V J n) × Mat (Leg V J n) (Leg U I m) :=
  (X ⊗ₖ e (slot j p.1 v), Xᵀ ⊗ₖ (e (slot j p.2ᵀ v))ᵀ)

def twist (b : Bool) (η : ℂ) (p : Mat I J × Mat J I) : Mat I J × Mat J I :=
  if b then (η • p.2ᵀ, η • p.1ᵀ) else p

def transform [Fintype I] [Fintype J] (C : Mat I I) (D E : Mat J J) (F : Mat I I)
    (p : Mat I J × Mat J I) : Mat I J × Mat J I := (C * p.1 * Dᵀ, E * p.2 * Fᵀ)

/-- The action with or without exchange on two opposite blocks. -/
def Paired (U V : Type) [Fintype U] [Fintype V] [Fintype I] [Fintype J]
    (e : Coordinates I J m n) : Prop :=
  ∀ (A : Mat U U) (B : Mat V V) (C : Mat I I) (D E : Mat J J) (F : Mat I I)
    (b : Bool) (η : ℂ) (g : SL₂) (j : Slots m n) (X : Mat U V) (p : Mat I J × Mat J I)
    (v : Space (degree m n j)),
    transform (A ⊗ₖ (C ⊗ₖ plane m g)) (B ⊗ₖ (D ⊗ₖ plane n g))
      (B ⊗ₖ (E ⊗ₖ plane n g)) (A ⊗ₖ (F ⊗ₖ plane m g)) (twist b η (pairVec e j X p v)) =
      pairVec e j (A * X * Bᵀ) (transform C D E F (twist b η p)) (act _ g v)

/-- Interchange on a square block in a multiplicity eigenspace. -/
def Interchange (U : Type) [Fintype U] [Fintype I] (e : Coordinates I I m m) : Prop :=
  ∀ (A : Mat U U) (C D : Mat I I) (g : SL₂) (δ η : ℂ)
    (j : Slots m m) (X : Signed U δ) (Y : Mat I I) (v : Space (degree m m j)),
    (A ⊗ₖ (C ⊗ₖ plane m g)) * (η • (X.val ⊗ₖ e (slot j Y v))ᵀ) * (A ⊗ₖ (D ⊗ₖ plane m g))ᵀ =
      (A * X.val * Aᵀ) ⊗ₖ e (slot j (C * ((η * δ * (-1 : ℂ) ^ j.val) • Yᵀ) * Dᵀ) (act _ g v))

end StandardBlocks
open StandardBlocks

/-- Tensor coordinates for each kind of standard block in the adjoint action. -/
def StandardBlocksStatement : Prop := ArthurSlotsStatement → ArthurStandardStatement.{0,0} →
  ArthurPowerStatement → ArthurTensorStatement → MultiplicityTensorsStatement.{0,0,0,0} →
  (∀ (U V I J : Type) [Fintype U] [Fintype V] [Fintype I] [Fintype J] (m n : ℕ),
    ∃ e : Coordinates I J m n, Rectangles U V e ∧ Ordinary U V e ∧ Paired U V e) ∧
  ∀ (U I : Type) [Fintype U] [Fintype I] (m : ℕ),
    ∃ e : Coordinates I I m m, Diagonals U e ∧ Ordinary U U e ∧ Interchange U e ∧
      ∀ j : Slots m m, Odd (degree m m j + 1) ∧ SimpleFactor (rep (degree m m j))

end Langlands.Stabilization.StandardModel
