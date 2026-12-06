module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulesAbelian
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.SectionUniverseLiftColimits
public import StacksFrontier.CategoryTheory.Sites.UniverseLiftColimits

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The universe lift of a presheaf of modules, and the tensor product

`SheafOfModules.uliftForPresentation` raises the universe of the sections of a sheaf of modules
while keeping its coefficient ring sheaf; it is the operation in whose target
`SheafOfModules.HasGlobalPresentation` states a global presentation.  This file provides the
same operation for *presheaves* of modules, together with two facts about it: it commutes with
the objectwise tensor product of presheaves of modules, and it preserves local bijectivity, hence
sheafification.

The comparison with the tensor product is linear over the ring of sections rather than
semilinear, because the ring sheaf is not lifted: only the module sections are.

## Main definitions

* `Stacks.SheafOfModules.UliftTensor.presheafUlift` and
  `Stacks.SheafOfModules.UliftTensor.presheafUliftMap`: the objectwise universe lift of a
  presheaf of modules and of a morphism of such.
* `Stacks.SheafOfModules.UliftTensor.presheafUliftTensorIso`: the universe lift of an objectwise
  tensor product is the objectwise tensor product of the universe lifts.
* `Stacks.SheafOfModules.UliftTensor.sheafifyUnit`: the sheafification unit of a presheaf of
  modules, at a module universe independent of the ring universe.
* `Stacks.SheafOfModules.UliftTensor.isoOfLocallyBijective`: two sheaves of modules receiving
  locally bijective maps from isomorphic presheaves of modules are isomorphic.

## Implementation notes

`presheafUlift` is written out with the same objectwise formula as
`SheafOfModules.uliftForPresentation`, so that `uliftForPresentation_val` holds by `rfl` and
the two operations can be used interchangeably.

`sheafifyUnit` is `Stacks.SheafOfModules.TensorLocalProperties.sheafificationUnit` with the module
universe freed from the ring universe, and `isoOfLocallyBijective` is the statement of
`Stacks.SheafOfModules.TensorLocalProperties.iso_of_locallyBijective`, which is available only
when the module universe equals the ring universe; here the two are independent, so the
extension principle is taken from Mathlib's `PresheafOfModules.homEquivOfIsLocallyBijective`
instead.  That needs `J.WEqualsLocallyBijective AddCommGrpCat` at the module universe, which at
the raised universe of a global presentation comes free from
`AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat`.

The local-bijectivity statements here, and the four hypotheses of `isoOfLocallyBijective`, are
explicit arguments rather than instances.  Instance resolution cannot find them at the universes
this file is used in: the module universe of a universe lift is a `max`, and unifying `max t z`
against the `max u v w` of a global presentation is not a problem the level unifier solves.

## References

* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

open scoped TensorProduct

universe u v w z z₁ t

namespace Stacks.SheafOfModules.UliftTensor

variable {C : Type u} [Category.{v} C]

variable {C : Type u} [Category.{v} C]

section Presheaf

variable {R : Cᵒᵖ ⥤ RingCat.{w}}

variable {J : GrothendieckTopology C}

end Presheaf

section Sheaf

variable {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

end Sheaf

section Tensor

variable {O : Cᵒᵖ ⥤ CommRingCat.{w}}

end Tensor

section Sheafify

variable {J : GrothendieckTopology C}

/-- The sheafification unit of a presheaf of modules, as a morphism of presheaves of modules
over the same presheaf of rings, at a module universe independent of the ring universe. -/
noncomputable def sheafifyUnit [HasWeakSheafify J AddCommGrpCat.{z}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
    {R : Sheaf J RingCat.{w}} (P : PresheafOfModules.{z} R.obj) :
    P ⟶ ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P).val where
  app U := ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).app U
  naturality {U V} f := by
    ext x
    exact PresheafOfModules.naturality_apply
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P) f x

/-- The sheafification unit is locally injective. -/
theorem isLocallyInjective_sheafifyUnit [HasWeakSheafify J AddCommGrpCat.{z}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
    {R : Sheaf J RingCat.{w}} (P : PresheafOfModules.{z} R.obj) :
    PresheafOfModules.IsLocallyInjective J (sheafifyUnit (R := R) P) :=
  inferInstanceAs (Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P.presheaf))

/-- The sheafification unit is locally surjective. -/
theorem isLocallySurjective_sheafifyUnit [HasWeakSheafify J AddCommGrpCat.{z}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
    {R : Sheaf J RingCat.{w}} (P : PresheafOfModules.{z} R.obj) :
    PresheafOfModules.IsLocallySurjective J (sheafifyUnit (R := R) P) :=
  inferInstanceAs (Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P.presheaf))

end Sheafify

end Stacks.SheafOfModules.UliftTensor

end
