import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrection
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitStatement
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Analyticity of a parameter-dependent weighted limit

Taylor coefficient formula for the limit in the proof of Proposition 2.3
of Arthur, *Canonical normalization of weighted characters and a transfer conjecture*.
-/

noncomputable section
open Langlands.GMFamily Filter
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

section Ray

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (ξ : StrongDual ℝ a)
    (c : Finset E → StrongDual ℝ a → ℂ)

/-- The numerators on a ray divided by the chamber denominators at its direction. -/
def raySum (t : ℝ) : ℂ :=
  ∑ S ∈ parabolics R a, c S (t • ξ) * (theta a S ξ)⁻¹

/-- Taylor coefficient at the degree of the homogeneous chamber denominators. -/
def rayWeight : ℂ :=
  let k := Module.finrank ℝ (relativeSpace R a)
  (k.factorial : ℝ)⁻¹ • iteratedDeriv k (raySum R a ξ c) 0

end Ray

/-- If the weighted limits exist locally and the chamber functions are jointly
analytic at the base point, the limit is analytic in the parameter. On any regular
ray one gets the same germ by taking a single Taylor coefficient. -/
def AnalyticWeightStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ ξ : StrongDual ℝ a, (∀ S ∈ parabolics R a, theta a S ξ ≠ 0) →
    ∀ {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (c : X → Finset E → StrongDual ℝ a → ℂ) (z : X → ℂ) (x : X),
      (∀ S ∈ parabolics R a, AnalyticAt ℝ (fun p : X × StrongDual ℝ a => c p.1 S p.2) (x, 0)) →
      (∀ᶠ y in 𝓝 x, HasWeight R a (c y) (z y)) →
      z =ᶠ[𝓝 x] (fun y => rayWeight R a ξ (c y)) ∧ AnalyticAt ℝ z x

end Langlands.TraceFormula.Ordinary.WeightedCharacter
