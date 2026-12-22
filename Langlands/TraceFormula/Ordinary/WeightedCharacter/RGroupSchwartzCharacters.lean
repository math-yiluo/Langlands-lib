import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSchwartz
import Langlands.TraceFormula.Ordinary.WeightedCharacter.InvariantSchwartz

/-! # Fourier inversion and invariant evaluation of the continuous R-group traces -/

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u v w x

/-- Arthur's character expansion and its inverse on central Schwartz tests.
The ambient trace family need only agree with the packet on compact lifts. -/
def SchwartzCharactersStatement : Prop :=
  ∀ (E : Type u) [Group E] [Fintype E] (Z : Subgroup E) (χ : Z →* ℂˣ)
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Representation ℂ G H) (R : E →* (H →L[ℂ] H)),
    IntertwiningBasis Z χ ρ R → ∀ (q : Packet Z χ ρ R)
    (C : Subgroup G) (ζ : C →* Circle) (Ξ σ : G → ℝ) (μ : Measure G) [IsHaarMeasure μ]
    (μC : Measure C) [IsHaarMeasure μC] [μC.Regular] [IsMulRightInvariant μC]
    [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
    (ν : Measure (LeftQuotient C)),
    SchwartzData ρ C ζ Ξ σ μ μC ν →
      ∃ L : E → CentralSchwartz Ξ σ C ζ →L[ℂ] ℂ,
        (∀ (r : E) (f : CentralSchwartz Ξ σ C ζ) (F : C_c(G, ℂ)),
          CentralLift.project μC ζ F = (f : G → ℂ) →
            IsTraceClass ((R r).comp (q.integrated μ F)) ∧
            L r f = operatorTrace ((R r).comp (q.integrated μ F))) ∧
        (∀ (a : Label Z χ) (θ : CentralSchwartz Ξ σ C ζ →L[ℂ] ℂ),
          (∀ (f : CentralSchwartz Ξ σ C ζ) (F : C_c(G, ℂ)),
            CentralLift.project μC ζ F = (f : G → ℂ) →
              (q.classes a).Traceable μ F ∧ θ f = (q.classes a).character μ F) ↔
          θ = (Fintype.card E : ℂ)⁻¹ • ∑ r : E, trace a r • L r) ∧
        ∀ (P : Type x) (π : Label Z χ → P) (Θ : P → CentralSchwartz Ξ σ C ζ →L[ℂ] ℂ),
          (∀ (a : Label Z χ) (f : CentralSchwartz Ξ σ C ζ) (F : C_c(G, ℂ)),
            CentralLift.project μC ζ F = (f : G → ℂ) → Θ (π a) f = (q.classes a).character μ F) →
          ∀ r : E, L r = (InvariantSchwartz.virtualEval Θ (virtual π r)).comp
            (InvariantSchwartz.projection Θ)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
