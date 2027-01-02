import Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralQuotientHeight

/-! # A continuous lift from central to ordinary Schwartz tests -/

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open HarishChandraSchwartz (Space CompactOpenSubgroup IsBiInvariant nu)

universe u

/-- A single bounded cutoff on the height-minimizing locus lifts every
central character, with a common seminorm estimate at every level. -/
def CentralSchwartzLiftStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Z : Subgroup G),
    Z ≤ Subgroup.center G → IsClosed (Z : Set G) →
    ∀ (σ : G → ℝ) (K : CompactOpenSubgroup G),
    (∀ g, 0 ≤ σ g) → Continuous σ → (∀ d : ℝ, IsCompact {g | σ g ≤ d}) →
    (∀ k ∈ K.toSubgroup, ∀ l ∈ K.toSubgroup, ∀ g, σ (k * g * l) = σ g) →
    ∀ (μZ : Measure Z) [IsHaarMeasure μZ] [IsMulRightInvariant μZ],
    let τ := centralInfHeight Z σ
    ∃ (c : G → ℂ) (B : ℝ≥0), IsBiInvariant K.toSubgroup c ∧
      (∀ g, ‖c g‖ ≤ B) ∧ (∀ g, c g ≠ 0 → σ g = τ g) ∧
      (∀ g, Integrable (fun z : Z => c (z.val * g)) μZ ∧
        (∫ z : Z, c (z.val * g) ∂μZ) = 1) ∧
      ∀ (Ξ : G → ℝ) (ζ : Z →* Circle),
      ∃ L : CentralSchwartz Ξ τ Z ζ →L[ℂ] Space Ξ σ,
        ∀ f : CentralSchwartz Ξ τ Z ζ,
          (∀ g, L f g = c g * f g) ∧
          (∀ r, nu Ξ σ r (L f) ≤ B * nu Ξ τ r f) ∧
          (∀ J : CompactOpenSubgroup G, IsBiInvariant J.toSubgroup (f : G → ℂ) →
            IsBiInvariant (J.inf K).toSubgroup (L f)) ∧
          ∀ g, Integrable (fun z : Z => (ζ z : ℂ) * L f (z.val * g)) μZ ∧
            (∫ z : Z, (ζ z : ℂ) * L f (z.val * g) ∂μZ) = f g

end Langlands.TraceFormula.Ordinary.WeightedCharacter
