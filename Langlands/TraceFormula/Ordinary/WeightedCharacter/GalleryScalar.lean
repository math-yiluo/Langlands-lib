import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryDifference
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic

/-! # Relative changes of real multipliers at parallel crossings -/

noncomputable section
open Langlands.GMFamily Filter Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Real analytic multipliers whose squares descend to a common parameter
space. Adjacent quotients are constant along the corresponding wall,
expressed by cross multiplication to allow zeros. -/
def GalleryScalars (R : Finset E) (a : Submodule ℝ E) {G : Type v} (Z : StrongDual ℝ a → G)
    (c : Finset E → StrongDual ℝ a → ℂ) : Prop :=
  (∀ S ∈ parabolics R a, AnalyticOnNhd ℝ (c S) Set.univ ∧
    (∀ p, c S p = ((c S p).re : ℂ)) ∧ Dense {p | c S p ≠ 0} ∧
      ∀ p q, Z p = Z q → c S p ^ 2 = c S q ^ 2) ∧
  ∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a S T v →
    ∀ p q : StrongDual ℝ a, p v = q v → c S p * c T q = c S q * c T p

/-- The relative change of a quotient is the same for every crossing
losing the given root. -/
def GalleryScalarStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      (Z : StrongDual ℝ a → G), IsOpenQuotientMap Z →
    (∀ d, ∃ g, ∀ x, Z (x + d) = Z x * g) →
    ∀ c, GalleryScalars R a Z c →
    ∀ r ∈ R, ∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a,
      IsAdjacentAlong R a S T v → r ∈ S → r ∉ T →
    ∀ U ∈ parabolics R a, ∀ V ∈ parabolics R a, ∀ w : a,
      IsAdjacentAlong R a U V w → r ∈ U → r ∉ V →
    ∀ x, (∀ Q ∈ parabolics R a, c Q x ≠ 0) → ∀ᶠ y in 𝓝 x,
      c S y / c S x / (c T y / c T x) = c U y / c U x / (c V y / c V x)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
