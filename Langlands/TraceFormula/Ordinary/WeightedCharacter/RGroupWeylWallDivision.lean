import Langlands.LinearAlgebra.GMFamilySmoothDivision

/-! # Removing products of linear factors in a unitary parameter space -/

noncomputable section

open Filter Set Langlands.GMFamily
open scoped ContDiff Topology

universe u v w

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- A smooth numerator divided by linear factors has a smooth local
extension if the quotient has finite limits on a dense part of each wall.
Repeated factors are allowed. -/
def WeylWallDivisionStatement : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (ι : Type w) (s : Finset ι) (l : ι → V →L[ℝ] ℝ),
    (∀ i ∈ s, l i ≠ 0) →
    ∀ (U Ω : Set V), IsOpen U → Dense Ω → (∀ x ∈ Ω, ∀ i ∈ s, l i x ≠ 0) →
    ∀ (f g : V → E), ContDiffOn ℝ ∞ g U →
      (∀ x ∈ U, x ∈ Ω → g x = imaginaryProduct s l x • f x) →
      (∀ i ∈ s, ∀ x ∈ U, l i x = 0 → x ∈ closure
        {y | y ∈ U ∧ l i y = 0 ∧ ∃ z, Tendsto f (𝓝[Ω] y) (𝓝 z)}) →
      ∀ p ∈ U, ∃ h : V → E, ContDiff ℝ ∞ h ∧ f =ᶠ[𝓝[Ω] p] h

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
