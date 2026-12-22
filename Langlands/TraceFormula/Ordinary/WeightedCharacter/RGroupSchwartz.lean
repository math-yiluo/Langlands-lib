import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupIntegrated
import Langlands.TraceFormula.Ordinary.CentralTest
import Langlands.Representation.Smooth.Definitions

/-! # Continuous extension of the R-group trace to central Schwartz tests -/

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported InnerProductSpace Pointwise

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open HarishChandraSchwartz (CompactOpenSubgroup)

universe u v w

/-- Hypotheses on the central test space, weights, measures and representation
for the extension by compact open fixed spaces. -/
structure SchwartzData {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Representation ℂ G H) (C : Subgroup G) (ζ : C →* Circle) (Ξ σ : G → ℝ)
    (μ : Measure G) (μC : Measure C) [IsMulRightInvariant μC]
    [MeasurableSpace (LeftQuotient C)] (ν : Measure (LeftQuotient C)) : Prop where
  central : C ≤ Subgroup.center G
  closed : IsClosed (C : Set G)
  scalar : ∀ z : C, ∀ x, ρ z.val x = (ζ z : ℂ) • x
  compatible : IsCompatible C μ μC ν
  positive : ∀ g, 0 < Ξ g
  nonneg : ∀ g, 0 ≤ σ g
  continuous : Continuous σ
  invariant : ∀ (z : C) g, σ (z.val * g) = σ g
  level : ∃ K : CompactOpenSubgroup G,
    ∀ k ∈ K.toSubgroup, ∀ l ∈ K.toSubgroup, ∀ g, σ (k * g * l) = σ g
  sublevels : ∀ N : ℝ, ∃ D : Set G, IsCompact D ∧ {g | σ g ≤ N} ⊆ (C : Set G) * D
  integrable : ∃ s : ℝ, Integrable
    (fun q : LeftQuotient C => (Ξ q.out) ^ 2 * (1 + σ q.out) ^ (-s)) ν
  finite : ∀ K : CompactOpenSubgroup G, FiniteDimensional ℂ (fixedVectors ρ K.toSubgroup)
  bound : ∀ (K : CompactOpenSubgroup G) (x y : fixedVectors ρ K.toSubgroup),
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : G, ‖⟪(x : H), ρ g (y : H)⟫_ℂ‖ ≤ M * Ξ g

/-- The trace with the self-intertwiner extends uniquely from the projections of
compact lifts, assuming finite-dimensional fixed spaces and coefficient estimates. -/
def SchwartzStatement : Prop :=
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
    SchwartzData ρ C ζ Ξ σ μ μC ν → ∀ r : E,
      ∃! L : CentralSchwartz Ξ σ C ζ →L[ℂ] ℂ,
        ∀ (f : CentralSchwartz Ξ σ C ζ) (F : C_c(G, ℂ)), CentralLift.project μC ζ F = (f : G → ℂ) →
          IsTraceClass ((R r).comp (q.integrated μ F)) ∧
          L f = operatorTrace ((R r).comp (q.integrated μ F))

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
