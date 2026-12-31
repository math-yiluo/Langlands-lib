import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryIndex
import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryScalar

/-! # Rank-one factors of relative real multipliers -/

noncomputable section
open Langlands.GMFamily Filter Topology Classical

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- Each oriented root line gives a factor equal to one at zero. Its pullback
is the relative quotient across every adjacent pair losing the index. -/
def GalleryFactors {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) (P A : Finset E)
    (c : Finset E → StrongDual ℝ a → ℂ) (x : StrongDual ℝ a) (C : E → ℝ → ℂ) : Prop :=
  (∀ r ∈ A, AnalyticAt ℝ (C r) 0 ∧ C r 0 = 1 ∧
    ∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a,
      IsAdjacentAlong R a S T v → r ∈ S → r ∉ T → ∀ᶠ d in 𝓝 (0 : StrongDual ℝ a),
        C r (d (restrictedRoot a r)) = c S (x + d) / c S x / (c T (x + d) / c T x)) ∧
  ∀ᶠ d in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a,
    (∏ r ∈ A, if r ∈ S then C r (d (restrictedRoot a r)) else 1) * (c P (x + d) / c P x) =
      c S (x + d) / c S x

/-- Factorization over the restricted root lines changing sign from `P`. -/
def GalleryProductStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      (Z : StrongDual ℝ a → G), IsOpenQuotientMap Z →
    (∀ d, ∃ g, ∀ x, Z (x + d) = Z x * g) →
    ∀ c, GalleryScalars R a Z c → ∀ P ∈ parabolics R a, ∀ A, GalleryIndex R a P A →
    ∀ x, (∀ Q ∈ parabolics R a, c Q x ≠ 0) → ∃ C, GalleryFactors R a P A c x C

end Langlands.TraceFormula.Ordinary.WeightedCharacter
