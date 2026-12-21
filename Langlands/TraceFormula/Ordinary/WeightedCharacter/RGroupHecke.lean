import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupIntegrated
import Langlands.TraceFormula.Ordinary.Nonarchimedean
import Langlands.Representation.Smooth.Definitions

/-! # Trace class and R-group expansion on central Hecke tests -/

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open Hecke (SmoothUnitaryCharacter)
open HarishChandraSchwartz (CompactOpenSubgroup)

universe u v w

/-- Finite dimensionality of compact open fixed spaces suffices for the trace
formula on every lift of a central Hecke test. -/
def HeckeStatement : Prop :=
  ∀ (E : Type u) [Group E] [Fintype E] (Z : Subgroup E) (χ : Z →* ℂˣ)
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Representation ℂ G H) (R : E →* (H →L[ℂ] H)),
    IntertwiningBasis Z χ ρ R →
    (∀ K : CompactOpenSubgroup G, FiniteDimensional ℂ (fixedVectors ρ K.toSubgroup)) →
    ∀ (q : Packet Z χ ρ R) (C : Subgroup G) [C.Normal] (ω : SmoothUnitaryCharacter C),
      C ≤ Subgroup.center G → IsClosed (C : Set G) →
      (∀ z : C, ∀ x, ρ z.val x = (ω.toMonoidHom z : ℂ) • x) →
      ∀ (μ : Measure G) [IsHaarMeasure μ]
        (μC : Measure C) [IsHaarMeasure μC] [μC.Regular] [IsMulRightInvariant μC]
        [MeasurableSpace (LeftQuotient C)] (ν : Measure (LeftQuotient C)),
        IsCompatible C μ μC ν → ∀ f : NonarchimedeanHecke C ω,
        (∃ F : C_c(G, ℂ), CentralLift.project μC ω.toMonoidHom F = (f : G → ℂ)) ∧
        ∃ K : CompactOpenSubgroup G, ∀ F : C_c(G, ℂ),
          CentralLift.project μC ω.toMonoidHom F = (f : G → ℂ) →
          (∀ x, q.integrated μ F x ∈ fixedVectors ρ K.toSubgroup) ∧
          IsTraceClass (q.integrated μ F) ∧
          (∀ a, (q.classes a).Traceable μ F) ∧
          ∀ r : E, IsTraceClass ((R r).comp (q.integrated μ F)) ∧
            operatorTrace ((R r).comp (q.integrated μ F)) =
              Finsupp.lift ℂ ℂ _ (fun p => p.character μ F) (virtual q.classes r)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
