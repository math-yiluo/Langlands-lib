import Langlands.Representation.Finite.CentralCharacterExpansion
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-! # Finite character expansions on the R-group cover

Arthur, *On elliptic tempered characters*, (2.3), (2.4), (3.1) and (4.3),
and *A stable trace formula III*, §6, (6.2) and (6.4).
-/

noncomputable section

open Langlands.FiniteRep Langlands.FiniteRep.VirtualCharacter
open scoped TensorProduct ComplexConjugate

universe u v w

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] (Z : Subgroup E) (χ : Z →* ℂˣ)

/-- Irreducible classes of the cover `E` on which `Z` acts by `χ`. -/
def Label := {a : IrreducibleClass E // Classification.HasScalarCharacter (rep a).ρ Z.subtype χ}

/-- Essentiality for the lift `r`, before passing to Weyl orbits. -/
def Essential (r : E) : Prop := ∀ z : Z, IsConj r (z.val * r) → χ z = 1

instance [Fintype E] : Fintype (Label Z χ) := by
  have := CharacterCompleteness.finite_irreducibleClass (G := E)
  unfold Label
  exact Fintype.ofFinite _

variable {Z χ} {P : Type v} {D : Type w}

/-- The trace of `ρ`, with central character `χ`, as opposed to the trace of `ρᵛ`. -/
def trace (a : Label Z χ) : E → ℂ := character a.val.val

variable [Fintype E] (π : Label Z χ → P) (dual : P → D)

/-- The expansion of `τ`, using the *dual* action on the multiplicity spaces. -/
def virtual (r : E) : P →₀ ℂ := ∑ a, Finsupp.single (π a) (trace a r⁻¹)

/-- The expansion of `τᵛ` with constituents labelled using the original `χ`. -/
def contragredient (r : E) : D →₀ ℂ := ∑ a, Finsupp.single (dual (π a)) (trace a r)

/-- The tensor of the two virtual characters in the order of STF III, §6. -/
def diagonal (r : E) : P × D →₀ ℂ :=
  finsuppTensorFinsuppLid ℂ ℂ P D (virtual π r ⊗ₜ[ℂ] contragredient π dual r)

/-- Arthur (4.3) in its original order, with `J` taking the contragredient first. -/
def weightedSum (r : E) (J : D × P → ℂ) : ℂ :=
  ∑ b, ∑ a, trace b r * trace a r⁻¹ * J (dual (π b), π a)

/-- Character inversion, essentiality, central translation and the change of order in the
paired distribution. `L` evaluates the virtual characters in STF order. The equality
required of `J` and `L` only concerns the irreducible pairs in the inducing block. -/
def CharacterExpansionStatement : Prop :=
  ∀ {E : Type u} [Group E] [Fintype E] (Z : Subgroup E) (χ : Z →* ℂˣ),
    Z ≤ Subgroup.center E → ∀ {P : Type v} {D : Type w} (π : Label Z χ → P) (dual : P → D),
    (∀ a, (Fintype.card E : ℂ)⁻¹ • ∑ r : E, trace a r • virtual π r =
      Finsupp.single (π a) 1) ∧
    ∀ r : E,
      (∀ z : Z, virtual π (z.val * r) = (χ z : ℂ)⁻¹ • virtual π r ∧
        contragredient π dual (z.val * r) = (χ z : ℂ) • contragredient π dual r ∧
        diagonal π dual (z.val * r) = diagonal π dual r) ∧
      (∀ s : E, IsConj r s → virtual π s = virtual π r ∧
        diagonal π dual s = diagonal π dual r) ∧
      (¬ Essential Z χ r → virtual π r = 0 ∧ diagonal π dual r = 0) ∧
      (Function.Injective π → (Essential Z χ r ↔ virtual π r ≠ 0)) ∧
      (∀ (J : D × P → ℂ) (L : (P × D →₀ ℂ) →ₗ[ℂ] ℂ),
        (∀ a b, J (dual (π b), π a) = L (Finsupp.single (π a, dual (π b)) 1)) →
        weightedSum π dual r J = L (diagonal π dual r)) ∧
      (∀ (f g : P → ℂ) (J : D × P → ℂ),
        (∀ a b, J (dual (π b), π a) = f (π a) * conj (g (π b))) →
        weightedSum π dual r J =
          Finsupp.lift ℂ ℂ P f (virtual π r) * conj (Finsupp.lift ℂ ℂ P g (virtual π r)))

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
