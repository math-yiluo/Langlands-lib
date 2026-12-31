import Langlands.LinearAlgebra.GMFamilies

/-! # Indexing gallery walls by roots opposite to a base chamber -/

noncomputable section
open Langlands.GMFamily Submodule

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

/-- One ambient representative of each nonzero restricted root line,
with orientation opposite to the positive system `P`. -/
def GalleryIndex {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) (P A : Finset E) : Prop :=
  (∀ r ∈ A, r ∈ R ∧ r ∉ P ∧ restrictedRoot a r ≠ 0) ∧
  ∀ s ∈ R, restrictedRoot a s ≠ 0 →
    ∃! r, r ∈ A ∧ ℝ ∙ restrictedRoot a r = ℝ ∙ restrictedRoot a s

/-- Each index occurs at a crossing and each crossing changes just one index. -/
def GalleryIndexStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ P ∈ parabolics R a, (∃ A, GalleryIndex R a P A) ∧
    ∀ A, GalleryIndex R a P A →
      (∀ r ∈ A, ∃ S ∈ parabolics R a, ∃ T ∈ parabolics R a, ∃ v : a,
        IsAdjacentAlong R a S T v ∧ r ∈ S ∧ r ∉ T) ∧
      ∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a S T v →
        ∃! r, r ∈ A ∧ ¬ (r ∈ S ↔ r ∈ T)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
