import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupQuotient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzActionFamily
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Spanning the smooth commutant by Weyl operators -/

noncomputable section

open MeasureTheory Langlands.HarishChandraSchwartz Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u v w

/-- The sum of the Weyl translates of a rank-one operator. -/
def WeylAction.rankSum {W : Type u} [Group W] [Fintype W] {V : Type w}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (U : WeylAction W V) (v y x : V) : V :=
  ∑ a : W, inner ℂ (U.op a y) x • U.op a v

/-- Commuting with all the rank sums forces membership in the span of the Weyl operators.
This applies to every self-intertwiner when the rank sums are Schwartz operators. -/
def WeylSpanStatement : Prop :=
  ∀ (W : Type u) [Group W] [Fintype W] (V : Type w) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (U : WeylAction W V),
    (∀ T : Module.End ℂ V, (∀ v y x, T (U.rankSum v y x) = U.rankSum v y (T x)) →
      T ∈ Submodule.span ℂ (Set.range U.op)) ∧
    ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
      [Nonempty (CompactOpenSubgroup G)] (μ : Measure G) [μ.IsMulLeftInvariant]
      (Ξ σ : G → ℝ) (hw : L2Weights μ Ξ σ) (ρ : Representation ℂ G V)
      (hρ : IsAdmissible ρ) (hTρ : HasTemperedCoefficients Ξ σ ρ),
      (∀ v y, ∃ f : Space Ξ σ, ∀ x, schwartzAction hw hρ hTρ f x = U.rankSum v y x) →
      ∀ T : Module.End ℂ V, (∀ g x, T (ρ g x) = ρ g (T x)) →
        T ∈ Submodule.span ℂ (Set.range U.op)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
