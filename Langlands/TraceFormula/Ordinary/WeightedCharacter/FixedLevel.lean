import Langlands.TraceFormula.Ordinary.WeightedCharacter.OperatorNormalization
import Langlands.TraceFormula.Ordinary.Nonarchimedean
import Langlands.TraceFormula.Ordinary.CentralLift
import Langlands.Representation.Smooth.Definitions

/-! # Canonical weights of central Hecke tests at a compact open level -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals Langlands.GMFamily
open scoped CompactlySupported Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w t

open HarishChandraSchwartz (CompactOpenSubgroup IsBiInvariant)
open TraceChambers OperatorNormalization BanachWeight

namespace FixedLevel

/-- Integrated action of a compact lift in a possibly reducible unitary representation. -/
def integrated {G : Type t} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : Representation ℂ G H} (hi : ∀ g z, ‖ρ g z‖ = ‖z‖)
    (hc : ∀ z, Continuous fun g => ρ g z) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (F : C_c(G, ℂ)) : H →L[ℂ] H :=
  TwistedDiscrete.integratedOperator μ hi (fun z => (hc z).aestronglyMeasurable)
    F (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport)

/-- Orthogonal projection onto a finite-dimensional level. -/
def project {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] : H →L[ℂ] H :=
  letI := FiniteDimensional.complete ℂ V
  V.starProjection

end FixedLevel

open FixedLevel

/-- A level projection supplies the outer factor for the actual integrated central test.
Only analyticity of the intertwiner on each fixed vector is required. -/
def FixedLevelStatement : Prop :=
  ∀ {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (Z : Subgroup G) [Z.Normal] (ζ : Hecke.SmoothUnitaryCharacter Z),
    Z ≤ Subgroup.center G → IsClosed (Z : Set G) →
    ∀ (μ : Measure G) [IsHaarMeasure μ] (μZ : Measure Z) [IsHaarMeasure μZ]
    [μZ.Regular] [IsMulRightInvariant μZ] [MeasurableSpace (LeftQuotient Z)]
    (ν : Measure (LeftQuotient Z)), IsCompatible Z μ μZ ν →
    ∀ f : NonarchimedeanHecke Z ζ,
    (∃ F : C_c(G, ℂ), CentralLift.project μZ ζ.toMonoidHom F = (f : G → ℂ)) ∧
    (∃ J : CompactOpenSubgroup G, IsBiInvariant J.toSubgroup (f : G → ℂ)) ∧
    ∀ J : CompactOpenSubgroup G, IsBiInvariant J.toSubgroup (f : G → ℂ) →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Representation ℂ G H) [FiniteDimensional ℂ (fixedVectors ρ J.toSubgroup)]
    (hi : ∀ g z, ‖ρ g z‖ = ‖z‖) (hc : ∀ z, Continuous fun g => ρ g z),
    (∀ z : Z, ∀ y, ρ z.val y = (ζ.toMonoidHom z : ℂ) • y) →
    ∀ F : C_c(G, ℂ), CentralLift.project μZ ζ.toMonoidHom F = (f : G → ℂ) →
    let I := integrated hi hc μ F
    let P := project (fixedVectors ρ J.toSubgroup)
    (∀ F' : C_c(G, ℂ), CentralLift.project μZ ζ.toMonoidHom F' = (f : G → ℂ) →
      integrated hi hc μ F' = I) ∧
    IsTraceClass I ∧ P.comp I = I ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    ∀ {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S), RankOneTransitions R a N →
    ∀ x : StrongDual ℝ a, (∀ S ∈ parabolics R a, ∀ z ∈ fixedVectors ρ J.toSubgroup,
      AnalyticAt ℝ (fun Λ => N S (x + Λ) z) 0) →
    let D := canonicalBlock a A r s N x P (ContinuousLinearMap.id ℂ H)
    let W := limitOp R a D
    (∀ S ∈ parabolics R a, AnalyticAt ℝ (block a N x P (ContinuousLinearMap.id ℂ H) S) 0) ∧
    Tendsto (weightedSum R a D) (𝓝[regular R a] 0) (𝓝 W) ∧
    IsTraceClass (W.comp I) ∧
    operatorTrace (W.comp I) = canonicalWeight R a A r s (traced a N (fun _ => I)) x ∧
    (a = centralSpace R → W.comp I = I)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
