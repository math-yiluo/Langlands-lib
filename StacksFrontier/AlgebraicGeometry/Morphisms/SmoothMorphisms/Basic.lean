module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Defs
public import StacksFrontier.RingTheory.Smooth.Syntomic
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Smooth morphisms of schemes are syntomic

A smooth morphism of schemes is syntomic: around every point of the source one finds affine
opens on which the morphism is given by a smooth ring map, and a smooth ring map is syntomic.

The base change of a smooth morphism is smooth ([Stacks, Tag 01VB]); this is Mathlib's
`AlgebraicGeometry.smooth_isStableUnderBaseChange`, registered here.

## Main results

* `AlgebraicGeometry.syntomic_of_smooth` states that every smooth morphism of schemes is
  syntomic.

## Implementation notes

Smoothness is Mathlib's `AlgebraicGeometry.Smooth` class, and syntomicity is the pointwise
predicate `AlgebraicGeometry.Syntomic`. The proof chooses an affine open of the target
containing the image of the point and an affine open of the source inside its preimage, then
transfers smoothness of the induced ring map to syntomicity.

## References

* [Stacks Project, Tag 01VB](https://stacks.math.columbia.edu/tag/01VB)
* [Stacks Project, Tag 01VD](https://stacks.math.columbia.edu/tag/01VD)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A smooth morphism of schemes is syntomic. -/
@[stacks 01VD]
theorem syntomic_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] : Syntomic f := by
  intro x
  obtain ⟨V, hV, hfxV, -⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens (Opens.mem_top (f x))
  obtain ⟨U, hU, hxU, hUV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ f ⁻¹ᵁ V from hfxV)
  refine ⟨⟨U, hU⟩, hxU, ⟨V, hV⟩, hUV, ?_⟩
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  exact (f.smooth_appLE hV hU hUV).toAlgebra.syntomic _ _

end AlgebraicGeometry
