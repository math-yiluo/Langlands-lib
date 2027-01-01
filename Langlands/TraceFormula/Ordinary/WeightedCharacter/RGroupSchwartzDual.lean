import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupUnitaryDual
import Langlands.TraceFormula.Ordinary.CentralTest
import Mathlib.Topology.Algebra.Module.Star

/-! # Conjugating central Schwartz tests and their unitary traces -/

open MeasureTheory
open scoped CompactlySupported ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.UnitaryClass

open HarishChandraSchwartz (CompactOpenSubgroup)

universe u v

/-- The continuous trace is characterized by its values on tests obtained by
central projection of compact lifts. -/
def HasSchwartzTrace {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {Ξ σ : G → ℝ} {Z : Subgroup G}
    (π : UnitaryClass.{u,v} G) (ζ : Z →* Circle) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (μZ : Measure Z) (θ : CentralSchwartz Ξ σ Z ζ →L[ℂ] ℂ) : Prop :=
  ∀ l : CentralSchwartz Ξ σ Z ζ →L[ℂ] ℂ,
    (∀ (f : CentralSchwartz Ξ σ Z ζ) (F : C_c(G, ℂ)),
      CentralLift.project μZ ζ F = (f : G → ℂ) →
        π.Traceable μ F ∧ l f = π.character μ F) ↔ l = θ

/-- Complex conjugation on the central Schwartz space with compact open levels
and transport of the uniquely normalized trace to the contragredient. -/
def SchwartzDualStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Nonempty (CompactOpenSubgroup G)] (Ξ σ : G → ℝ) (Z : Subgroup G) (ζ : Z →* Circle),
    ∃ C : CentralSchwartz Ξ σ Z ζ ≃L⋆[ℂ] CentralSchwartz Ξ σ Z ζ⁻¹,
      (∀ f x, C f x = conj (f x)) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
        (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (μZ : Measure Z)
        (π τ : UnitaryClass.{u,v} G), IsContragredient π τ →
        ∀ θ : CentralSchwartz Ξ σ Z ζ →L[ℂ] ℂ, π.HasSchwartzTrace ζ μ μZ θ →
          ∃ ψ : CentralSchwartz Ξ σ Z ζ⁻¹ →L[ℂ] ℂ,
            τ.HasSchwartzTrace ζ⁻¹ μ μZ ψ ∧ ∀ f, ψ (C f) = conj (θ f)

end Langlands.TraceFormula.Ordinary.UnitaryClass
