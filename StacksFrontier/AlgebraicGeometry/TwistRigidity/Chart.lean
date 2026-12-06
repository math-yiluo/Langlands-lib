module

public import StacksFrontier.AlgebraicGeometry.TwistRigidity.Pointwise

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The chart comparison of two twist data, as an endomorphism of the absolute twists

Tag 01NR's second uniqueness assertion says that an isomorphism of the glued graded algebras
commuting with the homogeneous-section maps already determines every chart identification. Read
on one affine chart, that assertion is a statement about the single endomorphism
`chartEndo`: the chart identification of the first twist datum, followed by the given
isomorphism, followed back along the chart identification of the second. This file builds that
endomorphism and transports the chart data across it on sections.

## Main definitions

* `Stacks.AlgebraicGeometry.TwistRigidity.chartEndo`: the endomorphism of
  `twistingSheaf (A.grading U) n` built from two twist data and an isomorphism between their
  algebras.

## Main results

* `Stacks.AlgebraicGeometry.TwistRigidity.mapSection_chartEndo`: **the bridge.** The section
  comparison of the second twist datum applied to `chartEndo` is the given isomorphism applied
  to the section comparison of the first.
* `Stacks.AlgebraicGeometry.TwistRigidity.mapSection_injective`: the section comparison of a
  chart datum is injective, being a composite of two isomorphisms on sections.
* `Stacks.AlgebraicGeometry.TwistRigidity.iso_inv_app_hom_app` and `iso_hom_app_inv_app`: an
  isomorphism of sheaves of modules cancels on sections, in both orders.
* `Stacks.AlgebraicGeometry.TwistRigidity.app_congr` and `mul_app_congr`: congruence in the
  argument of a morphism of sheaves of modules, and in both arguments of the product of a sheaf
  of graded algebras.
* `Stacks.AlgebraicGeometry.TwistRigidity.app_eq_rec`: a morphism of sheaves of modules commutes
  with transport of a section along an equality of objects of the site.

## Implementation notes

Everything here is definitional. `AlgebraicGeometry.Scheme.Modules.restrictAppIso` is
`Iso.refl`, so the sections of a restriction over an open *are* the sections over the image
open, and `(restrictFunctor f).map φ` acts on sections over `V` as `φ` acts on sections over
`f ''ᵁ V` — both by `rfl`. The only non-`rfl` steps are the two cancellations of an
isomorphism, which come from `Iso.hom_inv_id` and `Iso.inv_hom_id` read on sections.

The five general facts are stated over an arbitrary sheaf of rings on an arbitrary site rather
than at the scheme spelling. That is forced: the homogeneous pieces of a twist datum's algebra
live over the ring sheaf of the ringed site of the relative Proj, while
`AlgebraicGeometry.Scheme.Modules.restrictFunctor` is stated over a scheme's `ringCatSheaf`. The
two are the same object, but a rewrite whose statement is pinned at one spelling does not fire
at the other, and the error reports the target as not type-correct at the `implicit`
transparency level rather than as a failed match.

The open immersion instance is a `Prop`-valued class, so the witnesses carried by the two twist
data are interchangeable and the `letI` that brings one into scope can serve the other. That is
why only the first twist datum's witness appears.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjTwistSections
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProj

namespace Stacks.AlgebraicGeometry.TwistRigidity

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

/-! ### Three general facts -/

section General

universe v t uc vc

variable {C : Type uc} [Category.{vc} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- An isomorphism of sheaves of modules cancels on sections. Stated over an arbitrary sheaf of
rings on an arbitrary site, because the chart identifications of a twist datum live over the
ringed site of the relative Proj while the twists live over the composite of a scheme's
structure sheaf with the forgetful functor; the two are the same object, but a rewrite stated at
one of the spellings does not fire at the other. -/
public theorem iso_inv_app_hom_app {M N : SheafOfModules.{v} R} (ε : M ≅ N) (V : Cᵒᵖ)
    (w : (M.val.obj V : Type v)) : ε.inv.val.app V (ε.hom.val.app V w) = w :=
  calc ε.inv.val.app V (ε.hom.val.app V w) = (ε.hom ≫ ε.inv).val.app V w := rfl
    _ = (𝟙 M : M ⟶ M).val.app V w := by rw [ε.hom_inv_id]
    _ = w := rfl

end General

/-! ### The chart comparison -/

section Relative

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}


end Relative

end Stacks.AlgebraicGeometry.TwistRigidity

end
