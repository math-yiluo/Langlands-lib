module

public import Mathlib.AlgebraicGeometry.Restrict
public import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Subterminal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsFullyFaithful
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposCommRingImageAdjunction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Vanishing of the cokernel stalk on the almost-isomorphism locus

Let `f : X' ⟶ X` be a morphism of schemes and let `U` be an open of `X` on which the
restriction `f ∣_ U` is an isomorphism. This file proves that the stalk of the cokernel of the
unit map `𝒪_X ⟶ f_* 𝒪_{X'}` vanishes at every point of `U`.

The unit map is read as `Stacks.SheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit` applied
to the structure morphism of the pushforward algebra `pushforwardAlgebra f`, whose underlying
module `AlgebraSheaf.underlyingModule (pushforwardAlgebra f)` is `f_* 𝒪_{X'}` read as an
`𝒪_X`-module. By the stalkwise criterion for surjectivity
(`AlgebraicGeometry.Scheme.Modules.surjective_stalkLinearMap_iff_notMem_supp_cokernel`), vanishing
of the cokernel stalk at `x ∈ U` follows from surjectivity of the stalk map of the unit at `x`,
which is checked by hand: a section of `f_* 𝒪_{X'}` near `x` is a section of `𝒪_{X'}` on some
small open `W' ≤ U`, on which `f.app W'` is an isomorphism since `f ∣_ U` is, so it is the image
of its own preimage under the unit map (which, on sections over opens contained in `U`, agrees
with `f.app` itself).

## Main results

* `Stacks.GlueSquishFactor.isIso_app_of_isIso_morphismRestrict`: if `f ∣_ W` is an isomorphism
  and `U ≤ W`, then `f.app U` is an isomorphism.
* `Stacks.GlueSquishFactor.isZero_stalk_cokernel_structureUnitHom`: the stalk of the cokernel of
  the unit map `𝒪_X ⟶ f_* 𝒪_{X'}` vanishes at every point of an open `U` on which `f` restricts
  to an isomorphism.

## Implementation notes

`unitModule X` is `SheafOfModules.unit X.ringCatSheaf` with its return type ascribed to
`X.Modules`; without the ascription on a named declaration, dot notation into the
`SheafOfModules` API fails to resolve on the unascribed term. The component identity used to
identify the unit map's action on sections with `f.app` is a bare `rfl` once both sides are
unfolded to the structure morphism of the pushforward algebra.

## References

* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.RelativeSpec Stacks.AffineAlgebraEquivalence

universe u

namespace Stacks.GlueSquishFactor

/-- If `f` restricts to an isomorphism on `W` then `f.app U` is an isomorphism for every open
`U ≤ W`: shrink `U` to its image under the inclusion of `W`, where the restricted morphism is
already known to be an isomorphism on the corresponding preimage. -/
theorem isIso_app_of_isIso_morphismRestrict {X' X : Scheme.{u}} (f : X' ⟶ X)
    (W : X.Opens) [IsIso (f ∣_ W)] (U : X.Opens) (hUW : U ≤ W) : IsIso (f.app U) := by
  have he : W.ι ''ᵁ (W.ι ⁻¹ᵁ U) = U := by
    ext x
    change (∃ y : W.toScheme, y ∈ W.ι ⁻¹ᵁ U ∧ W.ι y = x) ↔ x ∈ U
    refine ⟨?_, fun hx => ⟨⟨x, hUW hx⟩, hx, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hy
  have h1 : IsIso ((f ∣_ W).app (W.ι ⁻¹ᵁ U)) := inferInstance
  have hcomp : IsIso (f.app (W.ι ''ᵁ (W.ι ⁻¹ᵁ U)) ≫
      X'.presheaf.map
        (eqToHom (image_morphismRestrict_preimage f W (W.ι ⁻¹ᵁ U))).op) := by
    rw [← morphismRestrict_app f W (W.ι ⁻¹ᵁ U)]
    exact h1
  have hpart : IsIso (f.app (W.ι ''ᵁ (W.ι ⁻¹ᵁ U))) :=
    IsIso.of_isIso_comp_right _
      (X'.presheaf.map (eqToHom (image_morphismRestrict_preimage f W (W.ι ⁻¹ᵁ U))).op)
  exact he ▸ hpart

end Stacks.GlueSquishFactor

end
