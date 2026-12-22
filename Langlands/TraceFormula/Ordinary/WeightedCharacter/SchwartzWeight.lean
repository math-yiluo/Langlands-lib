import Langlands.TraceFormula.Ordinary.WeightedCharacter.SchwartzOperator

/-! # The two weighted actions on central Schwartz tests -/

open Filter MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals Langlands.GMFamily
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open HarishChandraSchwartz (CompactOpenSubgroup)
open TraceChambers OperatorNormalization BanachWeight

universe u v w t

/-- At a fixed unitary parameter the normalized and canonical weighted sums after
application of a Schwartz test give continuous actions, with continuous weighted traces. -/
def SchwartzWeightStatement : Prop :=
  ∀ {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Representation ℂ G H) (hi : ∀ g z, ‖ρ g z‖ = ‖z‖)
    (hc : ∀ z, Continuous fun g => ρ g z)
    (Z : Subgroup G) [Z.Normal] (ζ : Hecke.SmoothUnitaryCharacter Z) (Ξ σ : G → ℝ)
    (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ]
    (μZ : Measure Z) [IsHaarMeasure μZ] [μZ.Regular] [IsMulRightInvariant μZ]
    [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
    (ν : Measure (LeftQuotient Z)), RGroup.SchwartzData ρ Z ζ.toMonoidHom Ξ σ μ μZ ν →
    ∀ I : CentralSchwartz Ξ σ Z ζ.toMonoidHom →L[ℂ] (H →L[ℂ] H), RealizesLifts hi hc μ μZ I →
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    ∀ {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S), RankOneTransitions R a N →
    ∀ x : StrongDual ℝ a,
      (∀ J : CompactOpenSubgroup G, ∀ S ∈ parabolics R a, ∀ z ∈ fixedVectors ρ J.toSubgroup,
        AnalyticAt ℝ (fun Λ => N S (x + Λ) z) 0) →
      ∃ (U W : CentralSchwartz Ξ σ Z ζ.toMonoidHom →L[ℂ] (H →L[ℂ] H))
        (L M : CentralSchwartz Ξ σ Z ζ.toMonoidHom →L[ℂ] ℂ),
        ∀ f : CentralSchwartz Ξ σ Z ζ.toMonoidHom,
          let T := traced a N (fun _ => I f)
          let Q := ContinuousLinearMap.id ℂ H
          Tendsto (weightedSum R a (block a N x (I f) Q)) (𝓝[regular R a] 0) (𝓝 (U f)) ∧
          Tendsto (weightedSum R a (canonicalBlock a A r s N x (I f) Q))
            (𝓝[regular R a] 0) (𝓝 (W f)) ∧
          (x ∈ regularAxis a A r s → Tendsto (weightedSum R a (regularBlock a A r s N x (I f) Q))
            (𝓝[regular R a] 0) (𝓝 (W f))) ∧
          IsTraceClass (U f) ∧ IsTraceClass (W f) ∧
          L f = operatorTrace (U f) ∧ L f = weight R a (T x) ∧
          M f = operatorTrace (W f) ∧ M f = canonicalWeight R a A r s T x ∧
          (a = centralSpace R → U f = I f ∧ W f = I f)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
