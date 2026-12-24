import Langlands.Stabilization.StandardModel.ArthurPower
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-! # The Clebsch–Gordan decomposition for the Arthur plane -/

noncomputable section
set_option autoImplicit false
open scoped Classical Kronecker

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter GlobalGL ArthurPower

namespace ArthurTensor

abbrev Grid (m n : ℕ) := Fin (m+1) × Fin (n+1) → ℂ

/-- Degree after removing `j` determinant factors. -/
def degree (m n j : ℕ) := (m - j) + (n - j)

abbrev act (m : ℕ) (g : SL₂) : Space m →ₗ[ℂ] Space m := (rep m g).val.mulVecLin

abbrev both (m n : ℕ) (g : SL₂) : Grid m n →ₗ[ℂ] Grid m n :=
  ((rep m g).val ⊗ₖ (rep n g).val).mulVecLin

/-- On a square grid the tensor flip acts by the indicated sign. -/
def Parity {m n : ℕ} (j : ℕ) (x : Grid m n) : Prop :=
  ∀ h : m = n, ∀ i k : Fin (m+1),
    x (k, Fin.cast (congrArg Nat.succ h) i) = (-1 : ℂ) ^ j * x (i, Fin.cast (congrArg Nat.succ h) k)

/-- A direct sum of the indicated plane powers with the tensor action and,
for equal input degrees, the flip. -/
def Splits (m n r : ℕ) : Prop :=
  ∃ f : (j : Fin (r+1)) → Space (degree m n j) →ₗ[ℂ] Grid m n,
    Function.Bijective (fun x : (j : Fin (r+1)) → Space (degree m n j) => ∑ j, f j (x j)) ∧
    (∀ (j : Fin (r+1)) g v, f j (act (degree m n j) g v) = both m n g (f j v)) ∧
    ∀ (j : Fin (r+1)) v, Parity j (f j v)

end ArthurTensor

open ArthurTensor

/-- Tensor splitting and odd dimensions in the diagonal case. -/
def ArthurTensorStatement : Prop := ArthurPowerStatement →
  (∀ m n : ℕ, Splits m n (min m n)) ∧
  ∀ m : ℕ, ∀ j : Fin (m+1), Odd (degree m m j + 1)

end Langlands.Stabilization.StandardModel
