import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.Basic

/-! # Opposite normalizing factors along the imaginary axis

The rank-one quotient and its half shifts used in Arthur,
*Canonical normalization of weighted characters and a transfer conjecture*,
proof of Proposition 2.3, p. 8. -/

noncomputable section

open Filter
open scoped Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- A real coordinate in the imaginary dual. -/
def axis (t : ℝ) : ℂ := t * Complex.I

/-- Rank-one factors for opposite roots, with the adjoint relation on punctured
imaginary intervals. No values are prescribed at poles. -/
def IsOppositePair (r s : ℂ → ℂ) : Prop :=
  MeromorphicOn r (Set.range axis) ∧ MeromorphicOn s (Set.range axis) ∧
    ∀ t : ℝ, meromorphicOrderAt r (axis t) ≠ ⊤ ∧
      ∀ᶠ u in 𝓝[≠] t, s (axis u) = conj (r (axis u))

/-- The quotient of opposite factors with its removable singularities filled in
on the unitary axis. -/
def axisRatio (r s : ℂ → ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (r / s) (Set.range axis)

/-- The chamber product of the normalized half shifts of the opposite-root quotients.
The indexing set consists of the roots whose signs have changed. -/
def shiftProduct {ι : Type u} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Finset ι) (l : ι → V →L[ℝ] ℝ) (r s : ι → ℂ → ℂ) (p : V × V) : ℂ :=
  ∏ α ∈ A, axisRatio (r α) (s α) (axis (l α p.1 + l α p.2 / 2)) /
    axisRatio (r α) (s α) (axis (l α p.1))

/-- Opposite rank-one factors give an analytic unit on the imaginary axis, and
the chamber product is jointly real analytic in the base point and the displacement. -/
def AxisRatioStatement : Prop :=
  (∀ r s : ℂ → ℂ, IsOppositePair r s → ∀ t : ℝ,
    AnalyticAt ℂ (axisRatio r s) (axis t) ∧ ‖axisRatio r s (axis t)‖ = 1 ∧
    axisRatio r s =ᶠ[𝓝[≠] axis t] (r / s) ∧
    (AnalyticAt ℂ r (axis t) → AnalyticAt ℂ s (axis t) → s (axis t) ≠ 0 →
      axisRatio r s (axis t) = r (axis t) / s (axis t))) ∧
  ∀ {ι : Type u} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Finset ι) (l : ι → V →L[ℝ] ℝ) (r s : ι → ℂ → ℂ),
    (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    AnalyticOnNhd ℝ (shiftProduct A l r s) Set.univ ∧
    (∀ p, ‖shiftProduct A l r s p‖ = 1) ∧ (∀ x, shiftProduct A l r s (x, 0) = 1)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
