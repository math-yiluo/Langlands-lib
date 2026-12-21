import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! # The invariant Schwartz quotient in spectral coordinates

Arthur, *A stable trace formula I. General expansions*, §1, pp. 20–21 and §2, p. 26.
The test space and the continuous traces are parameters. -/

noncomputable section

open Filter
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w

variable {P : Type u} {C : Type v} [TopologicalSpace C] [AddCommGroup C] [Module ℂ C]
    (Θ : P → C →L[ℂ] ℂ)

/-- Tests with all tempered trace coordinates zero. -/
def traceKernel : Submodule ℂ C := ⨅ π, (Θ π).ker

/-- The space of tempered transforms with its quotient topology. -/
abbrev InvariantSchwartz := C ⧸ traceKernel Θ

namespace InvariantSchwartz

/-- The invariant image of a test. -/
def projection : C →L[ℂ] InvariantSchwartz Θ := (traceKernel Θ).mkQL

/-- Evaluation at a single tempered character. -/
def eval (π : P) : InvariantSchwartz Θ →L[ℂ] ℂ :=
  (traceKernel Θ).liftQL (Θ π) (iInf_le _ π)

/-- Evaluation on finite complex combinations of characters, linear in the coefficients. -/
def virtualEval : (P →₀ ℂ) →ₗ[ℂ] (InvariantSchwartz Θ →L[ℂ] ℂ) :=
  Finsupp.linearCombination ℂ (eval Θ)

/-- A choice of test for a given invariant image. No linearity is required. -/
def representative (x : InvariantSchwartz Θ) : C :=
  ((traceKernel Θ).mkQ_surjective x).choose

/-- Every sufficiently small input has a representative as small as prescribed, with
all the prescribed trace values simultaneously. -/
def HasSmallLifts {D : Type w} [TopologicalSpace D] [AddCommGroup D] [Module ℂ D]
    (W : P → D →L[ℂ] ℂ) : Prop :=
  ∀ U ∈ 𝓝 (0 : C), ∀ᶠ f in 𝓝 (0 : D), ∃ g ∈ U, ∀ π, Θ π g = W π f

/-- A criterion for a family of weighted characters to define a continuous map to the
invariant quotient, with its specialization to ordinary characters. -/
def LiftCriterionStatement : Prop :=
  ∀ {P : Type u} {C : Type v} [TopologicalSpace C] [AddCommGroup C] [Module ℂ C]
    [IsTopologicalAddGroup C] (Θ : P → C →L[ℂ] ℂ),
    (∀ x, projection Θ (representative Θ x) = x) ∧
    (∀ f τ, virtualEval Θ τ (projection Θ f) = τ.sum fun π a => a * Θ π f) ∧
    (∀ Φ : C →L[ℂ] InvariantSchwartz Θ, (∀ π f, eval Θ π (Φ f) = Θ π f) ↔
      Φ = projection Θ) ∧
    ∀ {D : Type w} [TopologicalSpace D] [AddCommGroup D] [Module ℂ D]
      [IsTopologicalAddGroup D] [ContinuousSMul ℂ D] (W : P → D →L[ℂ] ℂ),
      HasSmallLifts Θ W ↔ ∃! Φ : D →L[ℂ] InvariantSchwartz Θ,
        ∀ π f, eval Θ π (Φ f) = W π f

end InvariantSchwartz
end Langlands.TraceFormula.Ordinary.WeightedCharacter
