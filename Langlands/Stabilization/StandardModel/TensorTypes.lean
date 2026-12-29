import Langlands.Stabilization.StandardModel.AdjointSign

/-! # Distinguishing the two simple factors of an adjoint tensor -/

noncomputable section
set_option autoImplicit false
open scoped Matrix Classical
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter
universe v
namespace TensorTypes

/-- Equivalence of two matrix representations, allowing distinct size indices. -/
def Equivalent {G : Type*} [Group G] {m n : ℕ} (ρ : G →* ComplexGL m) (τ : G →* ComplexGL n) : Prop :=
  ∃ e : m = n, ∃ T : ComplexGL n, ∀ g, T * (e ▸ ρ : G →* ComplexGL n) g = τ g * T

/-- One simple parameter factor and one simple Arthur factor, before counting copies. -/
structure Label (P : Type v) [Group P] where
  m : ℕ+
  n : ℕ+
  mu : P →* ComplexGL m
  nu : SL₂ →* ComplexGL n
  simpleMu : SimpleFactor mu
  simpleNu : SimpleFactor nu

namespace Label
variable {P : Type v} [Group P] (A B : Label P)

abbrev Idx := Fin A.m × Fin A.n

def action (p : P) (h : SL₂) : Matrix A.Idx A.Idx ℂ :=
  Matrix.of fun i j => (A.mu p).val i.1 j.1 * (A.nu h).val i.2 j.2

def Same : Prop := Equivalent A.mu B.mu ∧ Equivalent A.nu B.nu

def Selected (root : ℂ) : Prop := SymplecticFactor A.mu ∧ root = -1 ∧ A.nu (-1) = -1

end Label
end TensorTypes
open TensorTypes

/-- A nonzero block of an intertwiner preserves both simple types, and hence
preserves the reduced sign test when the corresponding root numbers agree. -/
def TensorTypesStatement : Prop := ∀ {P : Type v} [Group P] (A B : Label P),
  (∀ M : Matrix B.Idx A.Idx ℂ, M ≠ 0 →
    (∀ p h, M * A.action p h = B.action p h * M) → A.Same B) ∧
  (A.Same B → (A.m : ℕ) = B.m ∧ (A.n : ℕ) = B.n ∧
    ∀ z : ℂ, A.Selected z ↔ B.Selected z)

end Langlands.Stabilization.StandardModel
