import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupTrace

/-! # Matrix units for the dual R-group multiplicity spaces

Finite representation theory for the decomposition of Arthur,
*On elliptic tempered characters*, §2, pp. 87–88.
-/

noncomputable section

universe u v

open Langlands.FiniteRep.VirtualCharacter

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] {Z : Subgroup E} {χ : Z →* ℂˣ}

/-- Matrix of the chosen irreducible representation in its fixed basis. -/
def matrix (a : Label Z χ) (g : E) : Matrix (Copies a) (Copies a) ℂ :=
  let b := Module.finBasis ℂ (rep a.val)
  LinearMap.toMatrix b b ((rep a.val).ρ g)

variable [Fintype E]

/-- Ratio of the degree of the representation to the order of the cover. -/
def ratio (a : Label Z χ) : ℂ := (Module.finrank ℂ (rep a.val) : ℂ) / Fintype.card E

/-- Finite Fourier sum selecting the matrix unit on a dual multiplicity space. -/
def unitOp {A : Type v} [Ring A] [Algebra ℂ A] (R : E →* A) (a : Label Z χ)
    (i j : Copies a) : A := ratio a • ∑ g : E, matrix a g i j • R g

/-- The matrix units and the action of the group on them for the inverse central character. -/
def MatrixUnitsStatement : Prop :=
  ∀ (E : Type u) [Group E] [Fintype E] (Z : Subgroup E) (χ : Z →* ℂˣ),
    Z ≤ Subgroup.center E →
    ∀ (A : Type v) [Ring A] [Algebra ℂ A] (R : E →* A),
    (∀ z : Z, R z.val = (χ z : ℂ)⁻¹ • 1) →
    (∑ a : Label Z χ, ∑ i, unitOp R a i i) = 1 ∧
    (∀ (r : E) (a : Label Z χ) (i j : Copies a),
      R r * unitOp R a i j = ∑ k, dualEntry a r k i • unitOp R a k j) ∧
    (∀ (a : Label Z χ) (i j k l : Copies a),
      unitOp R a i j * unitOp R a k l = if j = k then unitOp R a i l else 0) ∧
    (∀ (a b : Label Z χ), a ≠ b → ∀ (i j : Copies a) (k l : Copies b),
      unitOp R a i j * unitOp R b k l = 0) ∧
    ∀ T : A, (∀ g, Commute T (R g)) ↔ ∀ (a : Label Z χ) i j, Commute T (unitOp R a i j)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
