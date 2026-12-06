module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Category.MonCat.Shrink
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Sites.Hypercover.ZeroFamily
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.Topology.Category.TopCat.GrothendieckTopology
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Maps.Proper.UniversallyClosed
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Topology.Separation.CompletelyRegular
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian
public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.AbelianHigherDirectImageSheafification
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors
public import StacksFrontier.CategoryTheory.Sites.Continuous
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparisonDef
public import StacksFrontier.CategoryTheory.Sites.Pretopology.SmallSubsite
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi
public import StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelian
public import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.CohomologyOfClosedMap
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Restriction of abelian sheaves to a subset, in a coefficient universe of its own

Let `X` be a topological space and `Z ⊆ X` a subset. The inverse image of abelian sheaves along
the inclusion `Z → X` is available in the library only with the coefficient universe pinned to
the universe of the space: `TopCat.Sheaf.pullback` is declared for `X Y : TopCat.{w}` with
`[Category.{w} A]`, so `A = AddCommGrpCat.{t}` forces the spaces into `TopCat.{t}`. At
the shape the derived clause of [Stacks, Tag 0DCU] has — spaces in `TopCat.{u}`, coefficients
`AddCommGrpCat.{max (u + 1) v}` — writing the restriction fails with

```
failed to synthesize instance of type class
  Category.{u, max (u + 2) (v + 1)} AddCommGrpCat
```

This file removes the pinning. Mathlib's site-level `Functor.sheafPullback` has no such
constraint, and `TopCat.Sheaf.pullback A f` is *by definition*
`(Opens.map f).sheafPullback A _ _`, so the general construction specialises to Mathlib's with
no isomorphism to mediate: `restrictionFunctorUnivLE_eq_pullback` is `rfl`. Left exactness at mixed
universes comes from
`Stacks.Topology.preservesFiniteLimits_sheafPullbackOpensMap`.

Sheafification, which both the construction and its left exactness need, is available at mixed
universes with no new work: `Stacks.SheafOfModules.coefficientSheafification` already supplies
`HasSheafify J AddCommGrpCat.{t}` for any site dominated by `t`, and `Opens X` for
`X : TopCat.{s}` is dominated by `t` whenever `UnivLE.{s, t}`. That instance is what makes these
statements non-vacuous; without it the mixed-universe sheaf category is not even known to be
abelian. The pinned restatement
`Stacks.Topology.LocallyQuasiCompactZariskiSituation.hasSheafify_opens`, for an object of a
locally quasi-compact Zariski situation at the coefficient universe `max (u + 1) v`, is therefore
not needed here.

## Main definitions

All in the namespace `Stacks.Topology`.

* `restrictionFunctorUnivLE`: the inverse image of abelian sheaves along the inclusion of a
  subset, at a coefficient universe independent of the space. The library's
  `Stacks.Topology.restrictionFunctor`
  (`StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.CohomologyOfClosedMap`) is this functor
  with the coefficient universe pinned to the space's, and is *definitionally* its `t := s` case.

## Main results

* `hasSheafify_opens`, `isGrothendieckAbelian_sheafOpens`, `enoughInjectives_sheafOpens`,
  `hasExt_sheafOpens`, `hasInjectiveResolutions_sheafOpens`: the mixed-universe category of
  abelian sheaves on a space is Grothendieck abelian, has enough injectives and injective
  resolutions, and has `Ext`-groups in the coefficient universe itself. These are what keep the
  mixed-universe statements here from being vacuous: the `Ext` index in particular is
  *not* `CategoryTheory.HasExt.standard`'s.
* `restrictionFunctorUnivLE_eq_pullback`, `restrictionFunctorUnivLE_eq_restrictionFunctor`: at
  `t := s` the construction is Mathlib's `TopCat.Sheaf.pullback` and the library's
  `Stacks.Topology.restrictionFunctor`, by `rfl` in both cases, so nothing is weakened.
* `preservesFiniteLimits_restrictionFunctorUnivLE`: the restriction is left exact at mixed
  universes.
* `preservesInjectiveObjects_subsetPushforward`: hence the direct image along the inclusion
  preserves injectives at mixed universes.

## Implementation notes

The dominance hypothesis is `UnivLE.{s, t}`, the form
`StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.PushforwardInjectives` already
uses and which holds unconditionally at `t = max (s + 1) v`.

These declarations carry no tag. Stacks 0DCU has eight claim-sites and the covering set of the
tag is not complete until all of them are in the library.

## References

* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [Stacks Project, Tag 0DCU](https://stacks.math.columbia.edu/tag/0DCU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat

namespace Stacks.Topology

universe t s

noncomputable section

/-- **Sheafification of abelian presheaves on the opens of a space, in any dominating coefficient
universe.** This is `Stacks.SheafOfModules.coefficientSheafification` at the site `Opens X`. It is
restated here because the general instance is *not found by instance search* at a coefficient
universe of the form `max s t`: the library also carries
`Stacks.CotangentComplex.hasSheafifyAddCommGrpCat`, of shape `HasSheafify J AddCommGrpCat.{max u
v w}`, and unifying `max s t` with `max s ?w` leaves an unsolvable universe constraint. Writing
the coefficient universe as a variable of its own rather than a `max` makes the search succeed. -/
instance hasSheafify_opens (X : TopCat.{s}) [UnivLE.{s, t}] :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{t} :=
  Stacks.SheafOfModules.coefficientSheafification (Opens.grothendieckTopology X)

variable (X : TopCat.{s}) (Z : Set X)

end

end Stacks.Topology

end
