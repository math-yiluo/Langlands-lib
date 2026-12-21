import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupPacket

/-! # The lifted R-group trace on projected compactly supported tests -/

noncomputable section

universe u v w

open MeasureTheory Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] [Fintype E] {Z : Subgroup E} {χ : Z →* ℂˣ}
  {G : Type v} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ρ : Representation ℂ G H} {R : E →* (H →L[ℂ] H)}

/-- The action on the full induced space, computed on a compactly supported lift. -/
def Packet.integrated (q : Packet Z χ ρ R) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f : C_c(G, ℂ)) : H →L[ℂ] H :=
  TwistedDiscrete.integratedOperator μ q.isometry (fun x => (q.continuous x).aestronglyMeasurable)
    f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

/-- Trace expansion in unitary classes and descent through central projection. -/
def IntegratedStatement : Prop :=
  ∀ (E : Type u) [Group E] [Fintype E] (Z : Subgroup E) (χ : Z →* ℂˣ)
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Representation ℂ G H) (R : E →* (H →L[ℂ] H)),
    IntertwiningBasis Z χ ρ R → ∀ (q : Packet Z χ ρ R)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : C_c(G, ℂ)),
    (IsTraceClass (q.integrated μ f) ↔ ∀ a, (q.classes a).Traceable μ f) ∧
    (IsTraceClass (q.integrated μ f) → ∀ r : E,
      IsTraceClass ((R r).comp (q.integrated μ f)) ∧
      operatorTrace ((R r).comp (q.integrated μ f)) =
        Finsupp.lift ℂ ℂ _ (fun p => p.character μ f) (virtual q.classes r)) ∧
    ∀ (C : Subgroup G) (ζ : C →* Circle), C ≤ Subgroup.center G →
      (∀ z : C, ∀ x, ρ z.val x = (ζ z : ℂ) • x) →
      ∀ (μC : Measure C) [Measure.IsMulRightInvariant μC]
      [MeasurableSpace (LeftQuotient C)] (ν : Measure (LeftQuotient C)),
      IsCompatible C μ μC ν → ∀ f' : C_c(G, ℂ),
        CentralLift.project μC ζ f = CentralLift.project μC ζ f' →
          q.integrated μ f = q.integrated μ f'

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
