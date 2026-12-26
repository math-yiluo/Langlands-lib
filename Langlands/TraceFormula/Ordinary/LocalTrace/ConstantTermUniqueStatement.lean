import Langlands.TraceFormula.Ordinary.LocalTrace.ConstantTerm
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Uniqueness of the constant term along a regular region

Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991), p. 8 and the remark after (6.5)
on p. 46:
the constant term of the exponential polynomial approximating `K^T(f)` is uniquely determined
by `K^T(f)`. This module states the uniqueness and does not prove it. -/

set_option autoImplicit false

universe u v

namespace Langlands.TraceFormula.Ordinary.LocalTrace

/-- Let `W` be a finite-dimensional real normed space and `Λ` either `W` itself or a full
lattice in `W`. Let `α` be a finite family of linear forms and `δ` a real number such that some
nonzero `T₀` satisfies `δ‖T₀‖ < α(T₀)` for every `α`. Then an exponential polynomial on `Λ` tending to
zero as `T → ∞` with `δ‖T‖ ≤ α(T)` for every `α` has constant term zero. -/
def UniqueConstantTermStatement : Prop :=
  ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (Λ : AddSubgroup W) {ι : Type v} [Finite ι] (α : ι → W →ₗ[ℝ] ℝ) (δ : ℝ),
    (Λ = ⊤ ∨ (DiscreteTopology Λ ∧ Submodule.span ℝ (Λ : Set W) = ⊤)) →
    (∃ T₀ : W, T₀ ≠ 0 ∧ ∀ i, δ * ‖T₀‖ < α i T₀) →
    UniqueConstantTerm Λ (regionFilter Λ α δ)

end Langlands.TraceFormula.Ordinary.LocalTrace
