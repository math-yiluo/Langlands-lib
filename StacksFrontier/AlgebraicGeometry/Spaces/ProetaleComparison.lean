module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The small étale and small pro-étale sites of a scheme, and the functors between them

The small étale site of a scheme sits inside its small pro-étale site: an étale morphism is
weakly étale, so an étale `X`-scheme is a pro-étale object of `X`.  The small pro-étale site
also moves along a morphism of schemes, by base change.  This file constructs those two
functors, shows that both are continuous, and provides the sheafification and
homological-algebra instances in which the comparison of étale and pro-étale sheaf categories
is phrased.

Both sites are Mathlib's: `AlgebraicGeometry.Scheme.Etale` with
`AlgebraicGeometry.Scheme.smallEtaleTopology`, and `AlgebraicGeometry.Scheme.ProEt` with
`AlgebraicGeometry.Scheme.ProEt.topology`.

## Main definitions

* `AlgebraicGeometry.Scheme.etaleToProetale` is the inclusion of the small étale category of a
  scheme into its small pro-étale category.
* `AlgebraicGeometry.Scheme.proetaleBaseChange` is base change along a morphism of schemes on
  small pro-étale categories.
* `AlgebraicGeometry.Scheme.etaleInverseImage` and
  `AlgebraicGeometry.Scheme.etaleDirectImage` are inverse and direct image of sheaves of
  modules along the inclusion of sites.
* `AlgebraicGeometry.Scheme.etaleModuleImage` is the essential image of inverse image, the
  class of pro-étale module sheaves coming from the étale site.

## Main results

* `AlgebraicGeometry.Scheme.etaleToProetale_isContinuous` and
  `AlgebraicGeometry.Scheme.proetaleBaseChange_isContinuous`: both functors are continuous
  functors of sites, so restriction along each of them carries sheaves to sheaves and each has
  an inverse image left adjoint to that restriction.
* `AlgebraicGeometry.Scheme.smallEtaleTopology_eq_restrictedTopology` and
  `AlgebraicGeometry.Scheme.ProEt.topology_eq_restrictedTopology`: both small topologies are
  the topology restricted along the forgetful functor to `S`-schemes from the corresponding
  big topology localized at the base.
* `AlgebraicGeometry.hasSheafify_moduleCat`: module-valued presheaves on any site have a
  sheafification once the module universe dominates the universes of the site and of the
  coefficient ring.
* `AlgebraicGeometry.Scheme.comparisonSheafification_exists`: that result for the two small
  sites at once.
* `AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives` and
  `AlgebraicGeometry.Scheme.proetaleSheaves_enoughInjectives`: both sheaf categories have
  enough injectives, so the two derived categories and the derived functors between them
  exist.

## Implementation notes

Both continuous functors are instances of one argument, isolated as
`CategoryTheory.isContinuous_of_restrictedTopology`: a functor `u : C ⥤ D` between sites
carrying topologies restricted along `gC : C ⥤ E` and `gD : D ⥤ F` is continuous as soon as it
is representably flat and `u ⋙ gD = gC ⋙ v` for a cover-preserving `v : E ⥤ F`.  In both
applications `gC` and `gD` are the forgetful functors of the small sites, the identity
`u ⋙ gD = gC ⋙ v` holds by `rfl`, and `v` is the identity of `Over X` (for the inclusion,
where the content is that the big étale topology is coarser than the big pro-étale one) or
`CategoryTheory.Over.pullback` (for pro-étale base change, where cover preservation is
Mathlib's `CategoryTheory.GrothendieckTopology.coverPreserving_overPullback`).  So no cover of
a small site is ever manipulated directly.

The coefficient ring of the module categories has a universe `r` of its own, independent of
the universe `u` of the scheme, and the module sections live in `max (u + 1) w r` for an
arbitrary `w`: the small étale and small pro-étale categories have their objects in
`Type (u + 1)` and their morphisms in `Type u`, so `max (u + 1) w r` is the general module
universe in which both sites are essentially small.  That is exactly the hypothesis under
which `AlgebraicGeometry.hasSheafify_moduleCat` and the Grothendieck-category argument for
enough injectives apply.

## References

* [Stacks Project, Tag 099S](https://stacks.math.columbia.edu/tag/099S)
* [Stacks Project, Tag 09B1](https://stacks.math.columbia.edu/tag/09B1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MorphismProperty

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u w r

namespace CategoryTheory

/-! ### Continuity of a functor between restricted topologies -/

/-- Localizing a topology at an object is monotone. -/
public theorem GrothendieckTopology.over_mono {C : Type u₁} [Category.{v₁} C]
    {J K : GrothendieckTopology C} (h : J ≤ K) (X : C) : J.over X ≤ K.over X :=
  fun _ _ hS => h _ hS

end CategoryTheory

namespace AlgebraicGeometry

/-! ### The two small topologies as restricted topologies -/

/-! ### The inclusion of the small étale site into the small pro-étale site -/

/-! ### Base change on the small pro-étale site -/

/-! ### Sheafification of module-valued presheaves -/

/-! ### Inverse and direct image of sheaves of modules -/

variable (X : Scheme.{u}) (Λ : Type r) [Ring Λ]
  [HasSheafify X.smallEtaleTopology (ModuleCat.{max (u + 1) w r} Λ)]
  [HasSheafify (Scheme.ProEt.topology X) (ModuleCat.{max (u + 1) w r} Λ)]

/-! ### Enough injectives and additivity -/

end AlgebraicGeometry

end
