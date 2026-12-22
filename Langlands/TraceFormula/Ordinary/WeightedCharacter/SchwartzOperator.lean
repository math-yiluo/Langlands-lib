import Langlands.TraceFormula.Ordinary.WeightedCharacter.FixedLevel
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSchwartz

/-! # Integrated action on the central Schwartz space -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open HarishChandraSchwartz (CompactOpenSubgroup IsBiInvariant)
open FixedLevel

universe u v

/-- The operator representing a central Schwartz test agrees with the action of any
compact lift. This property alone determines the continuous operator-valued map. -/
def RealizesLifts {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : Representation ℂ G H} (hi : ∀ g z, ‖ρ g z‖ = ‖z‖)
    (hc : ∀ z, Continuous fun g => ρ g z) (μ : Measure G) [IsHaarMeasure μ]
    {Z : Subgroup G} (μZ : Measure Z) {ζ : Z →* Circle} {Ξ σ : G → ℝ}
    (I : CentralSchwartz Ξ σ Z ζ →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ (f : CentralSchwartz Ξ σ Z ζ) (F : C_c(G, ℂ)), CentralLift.project μZ ζ F = (f : G → ℂ) →
    I f = integrated hi hc μ F

/-- Two-sided finite-level action and the quotient integral for matrix entries. -/
def SchwartzOperatorStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Representation ℂ G H) (hi : ∀ g z, ‖ρ g z‖ = ‖z‖)
    (hc : ∀ z, Continuous fun g => ρ g z)
    (Z : Subgroup G) [Z.Normal] (ζ : Hecke.SmoothUnitaryCharacter Z) (Ξ σ : G → ℝ)
    (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ]
    (μZ : Measure Z) [IsHaarMeasure μZ] [μZ.Regular] [IsMulRightInvariant μZ]
    [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
    (ν : Measure (LeftQuotient Z)) (D : RGroup.SchwartzData ρ Z ζ.toMonoidHom Ξ σ μ μZ ν),
    ∃ I : CentralSchwartz Ξ σ Z ζ.toMonoidHom →L[ℂ] (H →L[ℂ] H),
      RealizesLifts hi hc μ μZ I ∧
      (∀ I' : CentralSchwartz Ξ σ Z ζ.toMonoidHom →L[ℂ] (H →L[ℂ] H),
        RealizesLifts hi hc μ μZ I' → I' = I) ∧
      ∀ f : CentralSchwartz Ξ σ Z ζ.toMonoidHom, IsTraceClass (I f) ∧
        ∀ J : CompactOpenSubgroup G,
          (∀ x y : fixedVectors ρ J.toSubgroup,
            let b := fun q : LeftQuotient Z => f q.out * ⟪(x : H), ρ q.out (y : H)⟫_ℂ
            Integrable b ν ∧ ⟪(x : H), I f (y : H)⟫_ℂ = ∫ q, b q ∂ν) ∧
          ((∀ k ∈ J.toSubgroup, ∀ l ∈ J.toSubgroup, ∀ g, σ (k * g * l) = σ g) →
            IsBiInvariant J.toSubgroup (f : G → ℂ) →
            letI := D.finite J
            let P := project (fixedVectors ρ J.toSubgroup)
            P.comp (I f) = I f ∧ (I f).comp P = I f)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
