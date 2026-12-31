import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryProduct
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RegularNormalization

/-! # Half shift of the full intertwining weight -/

noncomputable section
open Langlands.GMFamily Filter Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

/-- Multiply each chamber by the relative half shift of its weight. -/
def galleryHalfShift {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Submodule ℝ E) (m : Finset E → StrongDual ℝ a → ℂ) (x : StrongDual ℝ a)
    (J : Finset E → StrongDual ℝ a → ℂ) (S : Finset E) (d : StrongDual ℝ a) : ℂ :=
  (m S (x + (2 : ℝ)⁻¹ • d) / m S x) * J S d

/-- At a regular parameter, the half shift of the full weight on the raw
family gives the same weighted limit as the normalized family. -/
def GalleryHalfStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ P A, GalleryIndex R a P A →
    ∀ c m : Finset E → StrongDual ℝ a → ℂ, (∀ S ∈ parabolics R a, ∀ p, m S p = c S p ^ 2) →
    ∀ x, c P x ≠ 0 → (∀ᶠ d in 𝓝 0, c P (x + d) = c P x) →
    ∀ C, GalleryFactors R a P A c x C →
    ∀ B J : Finset E → StrongDual ℝ a → ℂ, IsFamilyGerm R a B →
    (∀ᶠ d in 𝓝 0, ∀ S ∈ parabolics R a, J S d = (c S x / c S (x + d)) * B S d) →
    IsFamilyGerm R a J ∧ IsFamilyGerm R a (galleryHalfShift a m x J) ∧
    (∀ᶠ d in 𝓝 0, ∀ S ∈ parabolics R a, galleryHalfShift a m x J S d =
      muNormalize a A (fun r t => C r t ^ 2) J S d) ∧
    ∀ z, HasWeight R a B z → HasWeight R a (galleryHalfShift a m x J) z

end Langlands.TraceFormula.Ordinary.WeightedCharacter
