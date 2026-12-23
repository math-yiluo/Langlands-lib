import Langlands.TraceFormula.Ordinary.CentralTest
import Langlands.Analysis.Local.QuotientMeasure

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped ENNReal Pointwise

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open HarishChandraSchwartz (CompactOpenSubgroup)

universe u

/-- Infimum of the height on the left coset, as a function on the group. -/
noncomputable def centralInfHeight {G : Type u} [Group G] (C : Subgroup G) (σ : G → ℝ)
    (g : G) : ℝ := ⨅ z : C, σ (z.val * g)

/-- Descent of a proper height and the damped square of a central-invariant weight.
The exponent of the damping factor is unchanged. -/
def CentralQuotientHeightStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (C : Subgroup G),
    C ≤ Subgroup.center G → IsClosed (C : Set G) →
    ∀ (σ : G → ℝ) (K : CompactOpenSubgroup G),
    (∀ g, 0 ≤ σ g) → Continuous σ → (∀ N : ℝ, IsCompact {g | σ g ≤ N}) →
    (∀ k ∈ K.toSubgroup, ∀ l ∈ K.toSubgroup, ∀ g, σ (k * g * l) = σ g) →
    let τ := centralInfHeight C σ
    (∀ g, ∃ z : C, σ (z.val * g) = τ g) ∧ (∀ g, 0 ≤ τ g) ∧ Continuous τ ∧
      (∀ (z : C) g, τ (z.val * g) = τ g) ∧
      (∀ k ∈ K.toSubgroup, ∀ l ∈ K.toSubgroup, ∀ g, τ (k * g * l) = τ g) ∧
      (∀ N : ℝ, {g | τ g ≤ N} ⊆ (C : Set G) * {g | σ g ≤ N}) ∧
      ∀ (μ : Measure G) [IsHaarMeasure μ] (μC : Measure C) [IsHaarMeasure μC]
        [IsMulRightInvariant μC] [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
        (ν : Measure (LeftQuotient C)), IsCompatible C μ μC ν →
        ∀ (Ξ : G → ℝ), Continuous Ξ → (∀ (z : C) g, Ξ (z.val * g) = Ξ g) →
        ∀ s : ℝ, (∫⁻ g, ENNReal.ofReal (Ξ g ^ 2 * (1 + σ g) ^ (-s)) ∂μ) < ⊤ →
          Integrable (fun q : LeftQuotient C => Ξ q.out ^ 2 * (1 + τ q.out) ^ (-s)) ν

end Langlands.TraceFormula.Ordinary.WeightedCharacter
