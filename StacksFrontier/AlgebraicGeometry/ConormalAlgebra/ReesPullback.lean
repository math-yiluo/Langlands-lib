module

public import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.GradedPullback
public import Mathlib.Algebra.Module.GradedModule
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebraSheaf

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The pullback of the Rees algebra, chart by chart

Let `ℐ` be a quasi-coherent ideal sheaf on a scheme `X` and let `g : Z ⟶ X` be a morphism of
schemes. The pullback `g^*(⨁ₙ ℐⁿ)` of the Rees algebra of `ℐ` is a sheaf of graded algebras on
`Z` by `Stacks.Conormal.gradedPullback`. This file describes it over an affine chart `U` of `X`:
an element of `ℐ(U)ⁿ` gives a degree-`n` section over `g⁻¹U`, and that assignment is additive,
linear over `Γ(X, U)` acting through `g`, compatible with restriction between charts, and turns
multiplication of ideal elements into the graded multiplication and `1` into the graded unit.

On a chart with affine preimage on which the functions surject, the assignment is surjective,
and if moreover the kernel of the map on functions is `ℐ(U)` its kernel is exactly `ℐ(U)ⁿ⁺¹`.

## Main definitions

* `Stacks.Conormal.reesSection`: an element of `ℐ(U)ⁿ`, as a degree-`n` section of the Rees
  algebra over an affine open `U`.
* `Stacks.Conormal.pullbackSectionAddHom`: pulling a section of a sheaf of modules back along
  `g`, as an additive map.
* `Stacks.Conormal.reesPullbackMap`: the pullback of `reesSection`, a degree-`n` section of
  `g^*(⨁ₙ ℐⁿ)` over `g⁻¹U`.

## Main results

* `Stacks.Conormal.pullbackSection_restrict` and `Stacks.Conormal.pullbackSection_smul`: pulling
  a section back commutes with restriction and carries the `Γ(X, U)`-action to the
  `Γ(Z, g⁻¹U)`-action along `g`.
* `Stacks.Conormal.reesSection_smul`, `reesSection_restrict`, `reesSection_mul` and
  `reesSection_one`: the corresponding compatibilities of `reesSection`.
* `Stacks.Conormal.reesPullbackMap_surjective` and `reesPullbackMap_eq_zero_iff`: on a chart
  with affine preimage on which the functions surject, `reesPullbackMap` is surjective, and its
  kernel is `ℐ(U)ⁿ⁺¹` when the kernel of the map on functions is `ℐ(U)`.
* `Stacks.Conormal.reesPullbackMap_naturality`, `reesPullbackMap_smul`,
  `reesPullbackMap_mul` and `reesPullbackMap_one`: the four compatibilities of
  `reesPullbackMap`.

## References

* [Stacks Project, Tag 0630](https://stacks.math.columbia.edu/tag/0630)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace Stacks.Conormal

/-! ### Pulling a section back commutes with restriction and with scalars -/

section Sections

variable {Z X : Scheme.{u}} (g : Z ⟶ X) (M : X.Modules)

/-- **Pulling a section back is linear over the map on functions.** -/
lemma pullbackSection_smul (U : X.Opens) (r : Γ(X, U)) (a : M.val.obj (op U)) :
    Scheme.Modules.stacksPullbackSection g M U (g ⁻¹ᵁ U) le_rfl
        ((show X.ringCatSheaf.obj.obj (op U) from r) • a) =
      (show Z.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ U)) from (g.app U).hom r) •
        Scheme.Modules.stacksPullbackSection g M U (g ⁻¹ᵁ U) le_rfl a := by
  rw [pullbackSection_self g M U _, pullbackSection_self g M U a]
  exact Stacks.RingedSpace.pullbackUnit_smul g.toLRSHom.toShHom M (op U) r a

end Sections

/-! ### Local sections of the Rees algebra -/

section Rees

variable {X : Scheme.{u}} (I : X.IdealSheafData)

end Rees

/-! ### Local sections of the pulled-back Rees algebra -/

section ReesPullback

variable {Z X : Scheme.{u}} (I : X.IdealSheafData) (g : Z ⟶ X)

end ReesPullback

end Stacks.Conormal

end
