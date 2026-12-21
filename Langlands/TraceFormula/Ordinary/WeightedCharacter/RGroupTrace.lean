import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupCharacters
import Langlands.Analysis.OperatorTrace

/-! # Hilbert space trace expansion for an R-group decomposition

Arthur, *On elliptic tempered characters*, §2, pp. 87–88, especially (2.3).
-/

noncomputable section

open Langlands.FiniteRep.VirtualCharacter Langlands.Analysis.OperatorIdeals

universe u v w x

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] {Z : Subgroup E} {χ : Z →* ℂˣ}

/-- Basis indices of the multiplicity space for a fixed label. -/
abbrev Copies (a : Label Z χ) := Fin (Module.finrank ℂ (rep a.val))

/-- Matrix coefficients in the dual of the chosen basis of the irreducible representation. -/
def dualEntry (a : Label Z χ) (r : E) (i j : Copies a) : ℂ :=
  let b := Module.finBasis ℂ (rep a.val)
  LinearMap.toMatrix b b ((rep a.val).ρ r⁻¹) j i

variable [Fintype E] {P : Type v} (π : Label Z χ → P)
  (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (V : P → Type x) [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]

/-- Bounded inclusion and projection maps resolving the identity, with the R-group
operators acting in the dual multiplicity spaces. -/
structure Resolution (R : E → H →L[ℂ] H) where
  inc (a : Label Z χ) (i : Copies a) : V (π a) →L[ℂ] H
  proj (a : Label Z χ) (i : Copies a) : H →L[ℂ] V (π a)
  retract (a : Label Z χ) (i j : Copies a) :
    (proj a i).comp (inc a j) = if i = j then ContinuousLinearMap.id ℂ _ else 0
  total : (∑ a, ∑ i, (inc a i).comp (proj a i)) = ContinuousLinearMap.id ℂ H
  action (r : E) (a : Label Z χ) (i : Copies a) :
    (R r).comp (inc a i) = ∑ j, dualEntry a r j i • inc a j

/-- The operator trace in (2.3) is the virtual evaluation of the constituent traces. -/
def TraceStatement : Prop :=
  ∀ (E : Type u) [Group E] [Fintype E] (Z : Subgroup E) (χ : Z →* ℂˣ)
    (P : Type v) (π : Label Z χ → P)
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : P → Type x) [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    [∀ p, CompleteSpace (V p)] (R : E → H →L[ℂ] H) (d : Resolution π H V R)
    (A : H →L[ℂ] H) (T : ∀ p, V p →L[ℂ] V p),
    (∀ a i, A.comp (d.inc a i) = (d.inc a i).comp (T (π a))) →
    (IsTraceClass A ↔ ∀ a, IsTraceClass (T (π a))) ∧
    (IsTraceClass A → ∀ r, IsTraceClass ((R r).comp A) ∧
      operatorTrace ((R r).comp A) =
        Finsupp.lift ℂ ℂ P (fun p => operatorTrace (T p)) (virtual π r))

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
