import Langlands.LinearAlgebra.GMFamilySmoothDivision
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Selecting rows with unitary exponential eigenvalues -/

noncomputable section

open Langlands.GMFamily
open scoped ContDiff

universe u v w r

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- For eigenvalues varying by unitary exponentials with exposed linear
forms, uniform decay on the regular common kernel and pairwise lifting at
zero suffice for simultaneous selection of the prescribed row values. -/
def WeylExponentialSelectionStatement : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (ι : Type w) [Fintype ι]
    (Y : ι → Type r) [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℂ (Y i)]
    [∀ i, FiniteDimensional ℂ (Y i)] (U : Set V), IsOpen U → (0 : V) ∈ U →
    ∀ (T : V → X →L[ℂ] X) (F : (i : ι) → V → X →L[ℂ] Y i)
      (a : ι → ℂ) (b : ι → V →L[ℝ] ℝ) (ρ : ℝ),
    let μ := fun i t => a i * Complex.exp (imaginaryFactor (b i) t)
    (∀ i, ‖a i‖ = 1) → (∀ i, ∃ v, ∀ j, i ≠ j → b j v < b i v) →
    ContDiffOn ℝ ∞ T U → (∀ i, ContinuousOn (F i) U) →
    (∀ t ∈ U, ∀ i x, F i t (T t x) = μ i t • F i t x) →
    (∀ t ∈ U, Function.Injective (fun i => μ i t) → ∀ i, Function.Surjective (F i t)) →
    ρ < 1 → (∀ t ∈ U, Function.Injective (fun i => μ i t) → ∀ z : ℂ, ∀ x : X,
      (∀ i, F i t x = 0) → x ≠ 0 → T t x = z • x → ‖z‖ ≤ ρ) →
    ∀ x : ι → X, (∀ i j, x i ≠ x j → Function.Surjective ((F i 0).prod (F j 0))) →
      ∃ y : X, ∀ i, F i 0 y = F i 0 (x i)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
