import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smooth projections for common kernels of eigenvector rows -/

noncomputable section

open scoped ContDiff

universe u v w r

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- Unit modulus eigenvalues and uniform decay on the common kernel give
smooth idempotents preserving the rows everywhere and separating their
joint values where the eigenvalues are distinct. -/
def WeylKernelProjectionStatement : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (ι : Type w) [Fintype ι]
    (Y : ι → Type r) [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℂ (Y i)]
    (U : Set V), IsOpen U → (0 : V) ∈ U →
    ∀ (T : V → X →L[ℂ] X) (μ : ι → V → ℂ) (F : (i : ι) → V → X →L[ℂ] Y i) (ρ : ℝ),
    ContDiffOn ℝ ∞ T U → (∀ i, ContDiffOn ℝ ∞ (μ i) U) →
    (∀ t ∈ U, ∀ i a, F i t (T t a) = μ i t • F i t a) →
    (0 : V) ∈ closure {t | Function.Injective (fun i => μ i t)} →
    (∀ t ∈ U, Function.Injective (fun i => μ i t) → ∀ i, ‖μ i t‖ = 1) →
    (∀ t ∈ U, Function.Injective (fun i => μ i t) → ∀ i, Function.Surjective (F i t)) →
    ρ < 1 → (∀ t ∈ U, Function.Injective (fun i => μ i t) → ∀ z : ℂ, ∀ x : X,
      (∀ i, F i t x = 0) → x ≠ 0 → T t x = z • x → ‖z‖ ≤ ρ) →
    ∃ W : Set V, W ⊆ U ∧ IsOpen W ∧ (0 : V) ∈ W ∧
      ∃ P : V → X →L[ℂ] X, ContDiffOn ℝ ∞ P W ∧ ∀ t ∈ W,
        (∀ a, P t (P t a) = P t a) ∧ (∀ i a, F i t (P t a) = F i t a) ∧
        (Function.Injective (fun i => μ i t) → ∀ a c,
          (∀ i, F i t a = F i t c) → P t a = P t c)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
