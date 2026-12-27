import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A smooth projection for interpolation of spectral rows -/

noncomputable section

open scoped ContDiff

universe u v

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- Near zero one can project smoothly along subspaces of the varying
range of dimension equal to its dimension at zero. -/
def WeylProjectionStatement : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (U : Set V), IsOpen U → (0 : V) ∈ U →
    ∀ Q : V → X →L[ℂ] X, ContDiffOn ℝ ∞ Q U →
    ∃ W : Set V, W ⊆ U ∧ IsOpen W ∧ (0 : V) ∈ W ∧
      ∃ P : V → X →L[ℂ] X, ContDiffOn ℝ ∞ P W ∧ ∀ t ∈ W,
        (∀ a, P t (P t a) = P t a) ∧
        LinearMap.ker (P t).toLinearMap ≤ LinearMap.range (Q t).toLinearMap ∧
        Module.finrank ℂ (LinearMap.ker (P t).toLinearMap) =
          Module.finrank ℂ (LinearMap.range (Q 0).toLinearMap)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
