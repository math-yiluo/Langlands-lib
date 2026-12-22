import Langlands.TraceFormula.Ordinary.CentralTest
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.TestFunctions

/-! # Extension of central distributions by compact open levels -/

open scoped Pointwise

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open HarishChandraSchwartz (CompactOpenSubgroup)

universe u v

/-- A formula on tests of compact support modulo `C` that extends continuously and
linearly at each compact open level has a unique continuous linear extension to
the full central Schwartz space. -/
def CentralSchwartzExtensionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (C : Subgroup G) (ζ : C →* Circle) (Ξ σ : G → ℝ),
    (∀ g, 0 < Ξ g) → Continuous σ → (∀ (z : C) g, σ (z.val * g) = σ g) →
    ∀ (K₀ : CompactOpenSubgroup G),
      (∀ k ∈ K₀.toSubgroup, ∀ l ∈ K₀.toSubgroup, ∀ g, σ (k * g * l) = σ g) →
      (∀ N : ℝ, ∃ D : Set G, IsCompact D ∧ {g | σ g ≤ N} ⊆ (C : Set G) * D) →
      ∀ {W : Type v} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
        [TopologicalSpace W] [T2Space W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
        [LocallyConvexSpace ℝ W] (T : (G → ℂ) → W),
        (∀ K : CompactOpenSubgroup G, ∃ L : CentralSchwartz.Level Ξ σ C ζ K →L[ℂ] W,
          ∀ f : CentralSchwartz.Level Ξ σ C ζ K, HasCompactSupportModulo C f → L f = T f) →
        ∃! L : CentralSchwartz Ξ σ C ζ →L[ℂ] W,
          ∀ f : CentralSchwartz Ξ σ C ζ, HasCompactSupportModulo C f → L f = T f

end Langlands.TraceFormula.Ordinary.WeightedCharacter
