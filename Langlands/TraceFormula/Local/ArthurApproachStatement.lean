import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # Approach to the identity off the root walls

The perturbations `a = t` of Arthur's limit (Mœglin–Waldspurger II.1.2(2)) run
through the split torus `(F^×)^T` off the walls `α(a) = ±1` of the nonzero
restricted roots. When every such root is a nonzero character of the torus, the
identity lies in the closure of this set, so the limit as `a → 1` is taken along a
nontrivial filter. -/

noncomputable section

set_option autoImplicit false

open Classical
open Filter Topology

namespace Langlands.TraceFormula.Local

open GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus)

universe u w

/-- If each nonzero restricted root `α` of `R` on `a` is read as a nonzero integral
character `χ α` of the split torus `(F^×)^T`, then the neighbourhoods of `1` in
`offRootWalls R a F χ`, the points where `|χ_α(t) - χ_α(t)^{-1}|_F ≠ 0` for every such
`α`, form a nontrivial filter. -/
def ArthurApproachStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) {T : Type} [Fintype T] (χ : a → T → ℤ),
    (∀ α ∈ (restrictedRoots a R).erase 0, χ α ≠ 0) →
    (𝓝[offRootWalls R a F χ] (1 : Torus F T)).NeBot

end Langlands.TraceFormula.Local
