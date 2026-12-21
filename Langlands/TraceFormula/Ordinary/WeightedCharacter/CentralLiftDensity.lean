import Langlands.TraceFormula.Ordinary.CentralLift
import Langlands.TraceFormula.Ordinary.Nonarchimedean

/-! # Compact lifts of central tests and density in the Schwartz space -/

open MeasureTheory MeasureTheory.Measure
open scoped CompactlySupported Pointwise

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open Hecke (SmoothUnitaryCharacter)
open HarishChandraSchwartz (CompactOpenSubgroup)

universe u

/-- Every continuous equivariant test of compact support modulo `Z` has a compact lift.
For totally disconnected groups with the given weights, tests admitting such lifts
are dense in the central Schwartz space. -/
def CentralLiftDensityStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Z : Subgroup G), IsClosed (Z : Set G) →
    ∀ (μZ : Measure Z) [IsHaarMeasure μZ] [μZ.Regular] [IsMulRightInvariant μZ],
      (∀ (ζ : Z →* Circle) (f : G → ℂ), Continuous f → IsEquivariant Z ζ f →
        HasCompactSupportModulo Z f → ∃ F : C_c(G, ℂ), CentralLift.project μZ ζ F = f) ∧
      (∀ [TotallyDisconnectedSpace G] [Z.Normal] (ω : SmoothUnitaryCharacter Z)
        (Ξ σ : G → ℝ), Z ≤ Subgroup.center G →
        Continuous Ξ → (∀ g, 0 < Ξ g) → Continuous σ → (∀ g, 0 ≤ σ g) →
        (∀ (z : Z) (g : G), Ξ (z.val * g) = Ξ g) →
        (∀ (z : Z) (g : G), σ (z.val * g) = σ g) →
        ∀ (K₀ : CompactOpenSubgroup G),
          (∀ k₁ ∈ K₀.toSubgroup, ∀ k₂ ∈ K₀.toSubgroup, ∀ g, σ (k₁ * g * k₂) = σ g) →
          (∀ N : ℝ, ∃ C : Set G, IsCompact C ∧ {g | σ g ≤ N} ⊆ (Z : Set G) * C) →
          Dense {f : CentralSchwartz Ξ σ Z ω.toMonoidHom |
            ∃ F : C_c(G, ℂ), CentralLift.project μZ ω.toMonoidHom F = (f : G → ℂ)})

end Langlands.TraceFormula.Ordinary.WeightedCharacter
