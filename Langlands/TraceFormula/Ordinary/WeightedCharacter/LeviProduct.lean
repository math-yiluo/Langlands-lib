import Langlands.TraceFormula.Ordinary.WeightedCharacter.AxisContinuation

/-! # Single Levi sum for a product of rank-one shifts with a chamber family -/

noncomputable section
open Langlands.GMFamily Classical

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

section Products

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a L : Submodule ℝ E) (A : Finset E) (p : E → ℝ → ℂ)

/-- The roots in the Levi with split space `L`. -/
def rootsIn (R : Finset E) (L : Submodule ℝ E) := R.filter fun α => restrictedRoot L α = 0

/-- The product of the scalar shifts with the signs of the chamber. -/
def scalarChambers := correct a A p (fun _ _ => 1)

/-- The inner weighted value of a product of shifts for the Levi `L`. -/
def leviCoefficient : ℂ := weight (rootsIn R L) a (scalarChambers a (rootsIn A L) p)

/-- The displacement function for an individual regularized opposite-root quotient. -/
def quotientShift (r s : E → ℂ → ℂ) (x : StrongDual ℝ a) (α : E) (t : ℝ) : ℂ :=
  relShift (onRootLine a (fun β => axisRatio (r β) (s β)) x α) (t / 2)

end Products

/-- Chamber independence, the single Levi sum, and application to unitary parameters. -/
def LeviProductStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R →
    (∀ p : E → ℝ → ℂ, (∀ α ∈ A, AnalyticAt ℝ (p α) 0 ∧ p α 0 = 1) →
      (∀ L ∈ leviSpaces R a, ∀ Q ∈ parabolics R L,
        HasWeight (leviRoots R Q) a (fun S => scalarChambers a A p (Q ∪ S))
          (leviCoefficient R a L A p)) ∧
      (∀ c : Finset E → StrongDual ℝ a → ℂ, IsFamilyGerm R a c →
        (∀ L ∈ leviSpaces R a,
          HasWeight R L (inducedFamily R L a c) (weight R L (inducedFamily R L a c))) ∧
        HasWeight R a (correct a A p c)
          (∑ L ∈ leviSpaces R a, leviCoefficient R a L A p * weight R L (inducedFamily R L a c)))) ∧
    (∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
      (∀ L ∈ leviSpaces R a, AnalyticOnNhd ℝ
        (fun x => leviCoefficient R a L A (quotientShift a r s x)) Set.univ) ∧
      (∀ T : StrongDual ℝ a → Finset E → StrongDual ℝ a → ℂ, AnalyticChambers R a T →
        ∀ x, canonicalWeight R a A r s T x =
          ∑ L ∈ leviSpaces R a, leviCoefficient R a L A (quotientShift a r s x) *
            weight R L (inducedFamily R L a (T x))))

end Langlands.TraceFormula.Ordinary.WeightedCharacter
