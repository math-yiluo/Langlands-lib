import Langlands.LinearAlgebra.GMFamilyRootWalls

/-! # Gallery induction with prescribed signs -/

noncomputable section
open Langlands.GMFamily

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

/-- Adjacent chambers differ exactly on one line of restricted roots.
A property propagating across all walls except those protected by `keep`
is constant along galleries with prescribed signs on the protected roots. -/
def GalleryPathStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a,
    (∀ v : a, IsAdjacentAlong R a S T v → ∀ r ∈ R,
      (¬ (r ∈ S ↔ r ∈ T)) ↔ ∃ t : ℝ, t ≠ 0 ∧ restrictedRoot a r = t • v) ∧
    ∀ keep : E → Prop, (∀ r ∈ R, keep r → (r ∈ S ↔ r ∈ T)) →
    ∀ P : Finset E → Prop, P S →
      (∀ Q ∈ parabolics R a, ∀ U ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a Q U v →
        (∀ r ∈ R, keep r → (r ∈ Q ↔ r ∈ U)) → P Q → P U) → P T

end Langlands.TraceFormula.Ordinary.WeightedCharacter
