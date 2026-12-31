import Langlands.LinearAlgebra.GMFamilies
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Baire.Lemmas

/-! # Comparing scalar changes at two crossings of a wall -/

noncomputable section
open Langlands.GMFamily Filter

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- Scalar changes along an oriented wall are independent of the crossing
up to additive constants, on the continuity locus. -/
def GalleryDifferenceStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      (Z : StrongDual ℝ a → G), IsOpenQuotientMap Z →
    (∀ d, ∃ g, ∀ x, Z (x + d) = Z x * g) →
    ∀ f : Finset E → StrongDual ℝ a → ℝ,
    (∀ S ∈ parabolics R a, (∀ x y, Z x = Z y → f S x = f S y) ∧
      ∀ᶠ x in residual (StrongDual ℝ a), ContinuousAt (f S) x) →
    (∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a S T v →
      ∀ d : StrongDual ℝ a, d v = 0 → ∀ᶠ x in residual (StrongDual ℝ a),
        f S (x + d) - f T (x + d) = f S x - f T x) →
    ∀ r ∈ R, ∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a,
      IsAdjacentAlong R a S T v → r ∈ S → r ∉ T →
    ∀ U ∈ parabolics R a, ∀ V ∈ parabolics R a, ∀ w : a,
      IsAdjacentAlong R a U V w → r ∈ U → r ∉ V →
    let F := fun x => (f S x - f T x) - (f U x - f V x)
    ∀ x y, ContinuousAt F x → ContinuousAt F y → F x = F y

end Langlands.TraceFormula.Ordinary.WeightedCharacter
