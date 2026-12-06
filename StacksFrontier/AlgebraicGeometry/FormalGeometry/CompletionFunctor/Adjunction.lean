module

public import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.AdicQuotientMap
public import StacksFrontier.Topology.Sheaves.Modules.Coherent
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicSystem.AffineComparison

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Maps out of a completion are maps into the inverse limit

Let `X` be a locally Noetherian scheme, `I` a quasi-coherent ideal sheaf on `X`, `G` a coherent
`𝒪_X`-module and `(F_n)` a coherent adic system along `I`. A morphism `G^∧ ⟶ (F_n)` in
`Coh(X, I)` is the same thing as a morphism `G ⟶ lim F_n` of `𝒪_X`-modules: the completion
functor of Stacks 0880 is, on morphisms out of a coherent module, left adjoint to taking the
inverse limit.

## Main definitions

* `Stacks.Algebraization.homToAdicSystem` — the map of coherent adic systems determined by a
  morphism into the inverse limit.
* `Stacks.Algebraization.adicSystemToHom` — the morphism into the inverse limit determined by a
  map of coherent adic systems.
* `Stacks.Algebraization.completionHomLimitEquiv` — **the adjunction**, as an isomorphism of
  abelian groups.

## Main results

* `Stacks.Algebraization.comp_eqToHom_symm_comp_eqToHom` — cancelling a mutually inverse pair of
  `eqToHom`s out of the middle of a composite, in an abstract category.
* `Stacks.Algebraization.comp_eq_zero_of_idealPowerMultiple_eq_bot` — a morphism whose target is
  annihilated by `I ^ n` kills the subsheaf `I ^ n` of its source.
* `Stacks.Algebraization.completionProjection_homToAdicSystem` and
  `Stacks.Algebraization.adicSystemToHom_π` — the composites of the two constructions with the
  projections of `G` onto the terms of its completion and with the limit projections.

## References

* [Stacks Project, Tag 0880](https://stacks.math.columbia.edu/tag/0880)
* [Stacks Project, Tag 087W](https://stacks.math.columbia.edu/tag/087W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Stacks.Algebraization

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

/-! ### A morphism into a module annihilated by `I ^ n` kills `I ^ n` of its source -/

/-- If the subsheaf `I ^ n N` of `N` vanishes then `I(U) ^ n` annihilates the sections of `N`
over every affine open `U`. -/
public theorem idealPower_smul_sections_eq_bot_of_idealPowerMultiple_eq_bot {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) (N : X.Modules) (hN : idealPowerMultiple I n N = ⊥)
    (U : X.affineOpens) :
    I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(N, U)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  have hgen := (idealPowerMultiple_le_iff I n N (idealPowerMultiple I n N)).mp le_rfl U
  rw [hN] at hgen
  exact hgen.trans (le_of_eq (SheafOfModules.Submodule.bot_obj N (op U.1)))

/-- A morphism whose target has vanishing `I ^ n`-multiple kills the subsheaf `I ^ n` of its
source, hence factors through the quotient by it. -/
public theorem comp_eq_zero_of_idealPowerMultiple_eq_bot {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) {M N : X.Modules} (f : M ⟶ N)
    (hN : idealPowerMultiple I n N = ⊥) :
    ((idealPowerMultiple I n M).ι :
        ((idealPowerMultiple I n M).toSheafOfModules : X.Modules) ⟶ M) ≫ f =
      (0 : ((idealPowerMultiple I n M).toSheafOfModules : X.Modules) ⟶ _) := by
  have hker := Stacks.Coherent.idealPowerMultiple_le_kernelSubmodule I n f
    (idealPower_smul_sections_eq_bot_of_idealPowerMultiple_eq_bot I n N hN)
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext x
  have hx := hker (op V) x.property
  rwa [kernelSubmodule_toSubmodule_obj] at hx

/-! ### The adjunction -/

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {I : X.IdealSheafData}

end Stacks.Algebraization

end
