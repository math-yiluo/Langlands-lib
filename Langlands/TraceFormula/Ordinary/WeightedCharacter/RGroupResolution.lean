import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupMatrixUnits

/-! # The Hilbert spaces of the dual R-group multiplicities -/

noncomputable section

universe u v

open Langlands.FiniteRep.VirtualCharacter

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] {Z : Subgroup E} {χ : Z →* ℂˣ}

/-- First index in the chosen basis of an irreducible representation. -/
def firstCopy (a : Label Z χ) : Copies a := by
  let := isIrreducible_rep a.val
  let : Nontrivial (rep a.val) := by
    by_contra h
    let : Subsingleton (rep a.val) := not_nontrivial_iff_subsingleton.mp h
    exact (bot_ne_top : (⊥ : Subrepresentation (rep a.val).ρ) ≠ ⊤)
      (Subrepresentation.ext (Subsingleton.elim _ _))
  exact ⟨0, Module.finrank_pos⟩

variable [Fintype E] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Fixed subspace of the first diagonal matrix unit for the given label. -/
abbrev constituent (R : E →* (H →L[ℂ] H)) (a : Label Z χ) : Submodule ℂ H :=
  (unitOp R a (firstCopy a) (firstCopy a)).toLinearMap.eqLocus
    (ContinuousLinearMap.id ℂ H).toLinearMap

/-- The Fourier units resolve the space and give unique constituent operators
for each bounded operator in the commutant of the lifted action. -/
def ResolutionStatement : Prop :=
  ∀ (E : Type u) [Group E] [Fintype E] (Z : Subgroup E) (χ : Z →* ℂˣ),
    Z ≤ Subgroup.center E →
    ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : E →* (H →L[ℂ] H)), (∀ z : Z, R z.val = (χ z : ℂ)⁻¹ • 1) →
    ∃ d : Resolution (id : Label Z χ → Label Z χ) H (fun a => ↥(constituent R a)) R,
      (∀ a, d.inc a (firstCopy a) = (constituent R a).subtypeL) ∧
      (∀ a i j, (d.inc a i).comp (d.proj a j) = unitOp R a i j) ∧
      (∀ a b, a ≠ b → ∀ i j, (d.proj a i).comp (d.inc b j) = 0) ∧
      ∀ A : H →L[ℂ] H, (∀ g, Commute A (R g)) ↔
        ∃! T : ∀ a : Label Z χ, constituent R a →L[ℂ] constituent R a,
          ∀ a i, A.comp (d.inc a i) = (d.inc a i).comp (T a)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
