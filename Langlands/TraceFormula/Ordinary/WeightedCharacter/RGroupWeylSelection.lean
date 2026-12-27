import Langlands.LinearAlgebra.GMFamilySmoothDivision

/-! # Selecting rows by pairwise surjectivity at the origin -/

noncomputable section

open Set Langlands.GMFamily
open scoped ContDiff

universe u v w r

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- If no three linear forms agree identically on any hyperplane, then
simultaneous selection at the origin follows from pairwise surjectivity
for differently prescribed rows and a smooth projection off the walls. -/
def WeylSelectionStatement : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (ι : Type w) [Fintype ι]
    (Y : ι → Type r) [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℂ (Y i)]
    [∀ i, FiniteDimensional ℂ (Y i)] (U : Set V), IsOpen U → (0 : V) ∈ U →
    ∀ (T P : V → X →L[ℂ] X) (μ : ι → V → ℂ) (F : (i : ι) → V → X →L[ℂ] Y i)
      (b : ι → V →L[ℝ] ℝ),
    ContDiffOn ℝ ∞ (fun t => (T t).restrictScalars ℝ) U →
    ContDiffOn ℝ ∞ (fun t => (P t).restrictScalars ℝ) U →
    (∀ i, ContDiffOn ℝ ∞ (μ i) U) → (∀ i, ContinuousOn (F i) U) →
    (∀ t ∈ U, ∀ i a, F i t (T t a) = μ i t • F i t a) →
    (∀ t ∈ U, ∀ i a, F i t (P t a) = F i t a) →
    (∀ t ∈ U, Function.Injective (fun i => μ i t) → ∀ a c,
      (∀ i, F i t a = F i t c) → P t a = P t c) →
    Function.Injective b →
    (∀ l : V →L[ℝ] ℝ, l ≠ 0 → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∃ t, l t = 0 ∧ (b i t ≠ b j t ∨ b i t ≠ b k t)) →
    (∀ i j, i ≠ j → ∃ c : V → ℂ, ContDiffOn ℝ ∞ c U ∧ ∀ t ∈ U,
      imaginaryFactor (b i - b j) t = c t * (μ i t - μ j t)) →
    ∀ x : ι → X, (∀ i j, x i ≠ x j → Function.Surjective ((F i 0).prod (F j 0))) →
      ∃ y : X, ∀ i, F i 0 y = F i 0 (x i)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
