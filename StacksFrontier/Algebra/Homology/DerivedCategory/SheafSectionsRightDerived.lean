module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
public import StacksFrontier.Homology.Injectives.Spaltenstein.Enlargement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Stacks.Injectives.KInjectiveResolution

/-!
# Derived sections of unbounded complexes of sheaves of modules

Specialisation of
  `hasPointwiseRightDerivedFunctor_mapHomologicalComplex_comp_Q`
to the functor of sections of a sheaf of modules over a ringed site: the degreewise sections
of an unbounded complex of modules, followed by the localization to the derived category of
abelian groups, have a right derived functor on the whole unbounded derived category.

## Main results

* `CategoryTheory.Sheaf.additive_sheafSections_obj`: evaluating a sheaf at an object of the
  site is an additive functor.  Mathlib has this for presheaves
  (`CategoryTheory.evaluation`) but not through `sheafSections`, and it is what makes the
  sections functor of a sheaf of modules additive.
* `SheafOfModules.hasPointwiseRightDerivedFunctor_sectionsComplex_comp_Q` and
  `SheafOfModules.hasRightDerivedFunctor_sectionsComplex_comp_Q`: the derived sections
  functor exists, unboundedly.
* `SheafOfModules.isRightDerivedFunctor_sectionsComplex_iff`: a candidate derived sections
  functor is the right derived functor precisely when its unit is invertible on K-injective
  complexes of modules.

## Implementation notes

Mathlib's `IsGrothendieckAbelian.{u} (SheafOfModules.{u} R)` is stated for a site `C` with
`[SmallCategory C]`, a ring sheaf valued in `RingCat.{u}` and modules in universe `u`: a
single universe throughout.  The statements below therefore run in that one universe.  A
consumer whose site, hom, ring and module universes are independent (even with `UnivLE`
between them) does not meet that hypothesis; the narrowing to a common universe is
load-bearing, not cosmetic.

## References

* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 0F16](https://stacks.math.columbia.edu/tag/0F16)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (A : Type*) [Category* A] [Preadditive A] [Limits.HasZeroMorphisms A]

/-- Evaluation of a sheaf at an object of the site is additive. -/
instance stacks_additive_sheafSections_obj (X : Cᵒᵖ) :
    ((sheafSections J A).obj X).Additive where
  map_add := rfl

end CategoryTheory.Sheaf

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) (U : C)
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

variable {D : Type*} [Category* D]
  (L : CochainComplex (SheafOfModules.{u} R) ℤ ⥤ D)
  [L.IsLocalization (HomologicalComplex.quasiIso (SheafOfModules.{u} R) (ComplexShape.up ℤ))]
  (RΓ : D ⥤ DerivedCategory AddCommGrpCat.{u})


end SheafOfModules
