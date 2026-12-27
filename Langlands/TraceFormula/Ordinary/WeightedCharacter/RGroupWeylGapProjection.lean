import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Projections determined by a generic spectral gap -/

noncomputable section

open scoped ContDiff

universe u v

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- A uniform lower bound on the eigenvalue norms on subspaces containing
the moving range gives a smooth family projecting along those subspaces
at generic parameters. -/
def WeylGapProjectionStatement : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (U Ω : Set V), IsOpen U → (0 : V) ∈ U → (0 : V) ∈ closure Ω →
    ∀ (Q : V → X →L[ℂ] X) (S : V → Submodule ℂ X) (k : ℕ) (δ : ℝ),
    ContDiffOn ℝ ∞ Q U → (∀ t ∈ U, LinearMap.range (Q t).toLinearMap ≤ S t) →
    0 < δ → (∀ t ∈ U, t ∈ Ω → Module.finrank ℂ (S t) = k) →
    (∀ t ∈ U, t ∈ Ω → ∀ z : ℂ, ∀ x ∈ S t, x ≠ 0 → Q t x = z • x → δ ≤ ‖z‖) →
    ∃ W : Set V, W ⊆ U ∧ IsOpen W ∧ (0 : V) ∈ W ∧
      ∃ P : V → X →L[ℂ] X, ContDiffOn ℝ ∞ P W ∧ ∀ t ∈ W,
        (∀ a, P t (P t a) = P t a) ∧
        LinearMap.ker (P t).toLinearMap ≤ S t ∧
        (t ∈ Ω → LinearMap.ker (P t).toLinearMap = S t)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
