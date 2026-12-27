import Langlands.Stabilization.StandardModel.MultiplicityForms
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Star.BigOperators

/-! # Simultaneous adjoints on a product of multiplicity groups -/

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace Langlands.Stabilization.StandardModel
open MultiplicitySplitting MultiplicityForms
namespace MultiplicityGroup

universe u

/-- Dimensions of the orthogonal, symplectic and paired general linear legs.
The symplectic entry is half the dimension. Weight zero drops a determinant. -/
structure Shape where
  o : ℕ
  s : ℕ
  p : ℕ
  orth : Fin o → ℕ
  symp : Fin s → ℕ
  linear : Fin p → ℕ
  weight : Fin o → ℕ

namespace Shape
variable (d : Shape)

abbrev Slot := Fin d.o ⊕ Fin d.s ⊕ (Fin d.p × Bool)

abbrev V : d.Slot → Type
  | .inl i => Fin (d.orth i)
  | .inr (.inl i) => Fin (d.symp i) ⊕ Fin (d.symp i)
  | .inr (.inr (i, _)) => Fin (d.linear i)

instance : ∀ i : d.Slot, Fintype (d.V i)
  | .inl i => inferInstanceAs (Fintype (Fin (d.orth i)))
  | .inr (.inl i) => inferInstanceAs (Fintype (Fin (d.symp i) ⊕ Fin (d.symp i)))
  | .inr (.inr (i, _)) => inferInstanceAs (Fintype (Fin (d.linear i)))

instance : ∀ i : d.Slot, DecidableEq (d.V i)
  | .inl i => inferInstanceAs (DecidableEq (Fin (d.orth i)))
  | .inr (.inl i) => inferInstanceAs (DecidableEq (Fin (d.symp i) ⊕ Fin (d.symp i)))
  | .inr (.inr (i, _)) => inferInstanceAs (DecidableEq (Fin (d.linear i)))

abbrev O (i : Fin d.o) : d.Slot := .inl i
abbrev Sp (i : Fin d.s) : d.Slot := .inr (.inl i)
abbrev genLeg (i : Fin d.p) (t : Bool) : d.Slot := .inr (.inr (i,t))

abbrev Tuple := ∀ i, (Matrix (d.V i) (d.V i) ℂ)ˣ

def J (i : Fin d.s) : Matrix (d.V (d.Sp i)) (d.V (d.Sp i)) ℂ := Matrix.J (Fin (d.symp i)) ℂ

/-- The two general linear legs act in the standard and contragredient coordinates. -/
def Equations (x : d.Tuple) : Prop :=
  (∀ i, (x (d.O i)).valᵀ * (x (d.O i)).val = 1) ∧
  (∏ i, (x (d.O i)).val.det ^ d.weight i) = 1 ∧
  (∀ i, (x (d.Sp i)).valᵀ * d.J i * (x (d.Sp i)).val = d.J i) ∧
  (∀ i, (x (d.genLeg i false)).valᵀ * (x (d.genLeg i true)).val = 1)

abbrev Action (G : Type u) [Group G] := ∀ i, Rep G (d.V i)

variable {d} {G : Type u} [Group G] (A : d.Action G)

def Presents : Prop := ∀ x : d.Tuple, d.Equations x ↔ ∃ g, ∀ i, A i g = x i

/-- The leg pairings for the multiplicity forms, including their transpose signs. -/
def Pairings : Prop :=
  (∀ i, Dual (A (d.O i)) (A (d.O i)) 1) ∧
  (∀ i, ∃ P, Dual (A (d.Sp i)) (A (d.Sp i)) P ∧ P.val = d.J i ∧ P.valᵀ = -P.val) ∧
  (∀ i, Dual (A (d.genLeg i false)) (A (d.genLeg i true)) 1)

end Shape
end MultiplicityGroup
open MultiplicityGroup

universe u

def MultiplicityGroupStatement : Prop := ∀ (d : Shape) {G : Type u} [Group G] (A : d.Action G),
  Shape.Presents A → Shape.Pairings A ∧
  (∀ g, ∃ h, ∀ i, mat (A i) h = (mat (A i) g)ᴴ) ∧
  ∀ i j, Closed (mat (A i)) (mat (A j))

end Langlands.Stabilization.StandardModel
