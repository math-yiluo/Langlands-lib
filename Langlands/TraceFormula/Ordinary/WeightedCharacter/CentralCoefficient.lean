import Langlands.TraceFormula.Ordinary.CentralTest
import Langlands.TraceFormula.Ordinary.CentralLift

/-! # Central Schwartz pairing with a coefficient bounded by the majorant -/

open MeasureTheory Langlands.QuotientIntegration
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open HarishChandraSchwartz (CompactOpenSubgroup nu)

universe u

/-- Integrate a coefficient times a Schwartz test on the quotient, with a
single seminorm estimate and equality to the integral on any compact lift. -/
def CentralCoefficientStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Nonempty (CompactOpenSubgroup G)] [MeasurableSpace G] [BorelSpace G]
    (C : Subgroup G) (ζ : C →* Circle) (Ξ σ : G → ℝ),
    (∀ g, 0 < Ξ g) → (∀ g, 0 ≤ σ g) →
    ∀ [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
      (ν : Measure (LeftQuotient C)) (r : ℝ),
      let B := fun q : LeftQuotient C => (Ξ q.out) ^ 2 * (1 + σ q.out) ^ (-r)
      Integrable B ν → ∀ (a : G → ℂ) (M : ℝ), Continuous a →
        (∀ (z : C) g, a (z.val * g) = (ζ z : ℂ) * a g) →
        0 ≤ M → (∀ g, ‖a g‖ ≤ M * Ξ g) →
        ∃ L : CentralSchwartz Ξ σ C ζ →L[ℂ] ℂ, ∀ f : CentralSchwartz Ξ σ C ζ,
          Integrable (fun q : LeftQuotient C => f q.out * a q.out) ν ∧
          L f = ∫ q : LeftQuotient C, f q.out * a q.out ∂ν ∧
          ‖L f‖ ≤ (nu Ξ σ r f).toReal * M * (∫ q, B q ∂ν) ∧
          ∀ (μ : Measure G) (μC : Measure C) [Measure.IsMulRightInvariant μC],
            IsCompatible C μ μC ν → ∀ F : C_c(G, ℂ), CentralLift.project μC ζ F = (f : G → ℂ) →
              L f = ∫ g, F g * a g ∂μ

end Langlands.TraceFormula.Ordinary.WeightedCharacter
