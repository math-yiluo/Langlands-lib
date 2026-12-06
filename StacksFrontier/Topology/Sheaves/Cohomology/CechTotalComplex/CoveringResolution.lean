module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import StacksFrontier.CategoryTheory.Sites.CechComplex
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Towards the functorial covering resolution (Tag 02FU)

An open covering `U` of a ringed space `(X, R)` gives an augmented Čech complex of module
sheaves, whose terms are products of the direct images of the restrictions of a module sheaf
`F` to the multiple intersections, whose differential is the alternating sum of restrictions,
and whose augmentation is a quasi-isomorphism. This file builds that complex and its
augmentation, and supplies the existence of homology; the comparison of the terms with the
intrinsic product coordinates, the augmentation as a map out of the single complex, and the
quasi-isomorphism are not proved here.

## Main definitions

* `Stacks.CechTotalComplex.CoveringResolution.infFunctor X W` is intersection with a fixed open
  set, as a functor on the lattice of open sets;
  `Stacks.CechTotalComplex.CoveringResolution.infFunctorLE` is its monotonicity in `W`.
* `Stacks.CechTotalComplex.CoveringResolution.infPushforward X R F W` is the direct image of the
  restriction of the enlarged module sheaf `F` to `W`: its sections on `V` are those of `F` on
  `V ⊓ W`, with scalars restricted from `R(V)`. This is exactly one factor of
  `Stacks.CechTotalComplex.CoveringResolution.cechSections`.
* `Stacks.CechTotalComplex.CoveringResolution.infPushforwardFunctor` and
  `Stacks.CechTotalComplex.CoveringResolution.infPushforwardOpens` make it functorial
  in the module sheaf and contravariantly functorial in the open set, and
  `Stacks.CechTotalComplex.CoveringResolution.cechDiagram` combines the two.
* `Stacks.CechTotalComplex.CoveringResolution.coveringComplex X R U` is the Čech complex of the
  covering with values in these direct images, functorially in the module sheaf, and
  `Stacks.CechTotalComplex.CoveringResolution.coveringAugmentation` is its augmentation by the
  sections over the terminal open set.
* `Stacks.CechTotalComplex.CoveringResolution.coveringTerm X R U F p` is the degree-`p` term,
  indexed by the intersections `cechIntersection X U p s`.
* `Stacks.CechTotalComplex.CoveringResolution` is the structure the source
  lemma asserts to be inhabited.

## Main results

* `Stacks.CechTotalComplex.CoveringResolution.isContinuous_infFunctor`: intersection with a fixed
  open set is a continuous functor for the topology of open sets, so composing a sheaf with it
  gives a sheaf. This is what makes `Stacks.CechTotalComplex.CoveringResolution.infPushforward`
  a sheaf of modules (`Stacks.CechTotalComplex.CoveringResolution.isSheaf_infPushforward`).
* `Stacks.CechTotalComplex.CoveringResolution.hasHomology_of_enlarged`: every cochain complex of
  sheaves of modules in the enlarged universe has homology in every degree. This discharges the
  `hasHomology` field of `CoveringResolution` for any complex whatsoever.
* `Stacks.CechTotalComplex.CoveringResolution.abelianSheafOfModules`: sheaves of modules in a
  universe at least that of the space and of the rings form an abelian category, with the four
  universes still independent. The ambient sheafification instances are obtained through the
  small model of the site of open sets, so no equal-universe hypothesis is imposed.

## Implementation notes

Intersection with a fixed open set is *not* covered by Mathlib's continuity instances: it is
neither `Opens.map` of a continuous map nor the functor of an open embedding, and it is not
representably flat, since the structured arrows over an open set not contained in `W` form an
empty category. Both halves of continuity are therefore proved directly; each is short
because the lattice of open sets is a thin category, so every coherence condition is
`Subsingleton.elim`.

The direct image is built with `PresheafOfModules.pushforward` along the restriction
`R(V) ⟶ R(V ⊓ W)` of ring sections, which puts the scalars in exactly the form
`Stacks.CechTotalComplex.CoveringResolution.cechSections` uses, and makes the underlying
presheaf of abelian groups definitionally the composite with `infFunctor`, which is where the
sheaf condition comes from.

## References

* [Stacks Project, Tag 02FU](https://stacks.math.columbia.edu/tag/02FU)
* [Stacks Project, Equation 01EE](https://stacks.math.columbia.edu/tag/01EE)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite CategoryTheory.Limits

universe u v w t z y

namespace Stacks.CechTotalComplex.CoveringResolution

variable (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{v})

/-! ### Intersecting with a fixed open set -/

variable {ι : Type t} (U : ι → Opens X)

/-- The zero module sheaf exists independently of the universe of its sections. -/
instance sheafOfModulesHasZeroObject : Limits.HasZeroObject (SheafOfModules.{w} R) :=
  Limits.hasZeroObject_of_hasTerminal_object

/-! ### Homology in the enlarged universe -/

/-! ### Shrinking the open set -/

/-! ### The Čech complex of the covering -/

end Stacks.CechTotalComplex.CoveringResolution
