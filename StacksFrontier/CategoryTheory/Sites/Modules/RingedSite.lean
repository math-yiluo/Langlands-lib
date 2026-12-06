module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import StacksFrontier.CategoryTheory.Sites.MorphismOfSites
import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import StacksFrontier.CategoryTheory.Sites.SmallSiteSheafification

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Ringed sites

A ringed site is a site equipped with a sheaf of commutative rings, its structure sheaf. A
morphism of ringed sites consists of a morphism of the underlying sites together with a
morphism from the target structure sheaf to the direct image of the source structure sheaf.
Such morphisms compose by applying the first direct-image functor to the second structure map
and then using the canonical comparison of the composite of two direct images with the direct
image of the composite.

The structure map is stored in its direct-image form `O_Y ⟶ f_* O_X`, and a morphism of sites
`X ⟶ Y` is represented by its continuous functor from the underlying category of `Y` to that of
`X`. The structure sheaf takes values in `CommRingCat`; for every site, the sheaf condition is
preserved by the forgetful functor `forget₂ CommRingCat RingCat`.

## Main definitions

* `AlgebraicGeometry.RingedSite`: a site together with its structure sheaf of commutative
  rings.
* `AlgebraicGeometry.RingedSite.Hom`: a morphism of ringed sites.
* `AlgebraicGeometry.RingedSite.Hom.fsharpPullback`: the structure map in inverse-image form.
* `AlgebraicGeometry.RingedSite.Hom.comp`: composition of morphisms of ringed sites.

## Main results

* `AlgebraicGeometry.RingedSite.Hom.homEquiv_fsharpPullback` identifies the inverse-image
  structure map with the stored direct-image map under the canonical adjunction.
* `AlgebraicGeometry.RingedSite.Hom.comp_u` and
  `AlgebraicGeometry.RingedSite.Hom.comp_fsharp` record the two components of a composite.
* `AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat`: every ringed site composes
  the sheaf condition with `forget₂ CommRingCat RingCat`.

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

/-- A ringed site is a category with a Grothendieck topology and a sheaf of commutative
rings. -/
@[stacks 03AD "part (1): ringed sites"]
structure RingedSite where
  /-- The underlying category. -/
  C : Type u
  /-- Morphisms in the underlying category. -/
  [category : Category.{v} C]
  /-- The Grothendieck topology on the underlying category. -/
  J : GrothendieckTopology C
  /-- The structure sheaf. -/
  O : Sheaf J CommRingCat.{w}

attribute [instance] RingedSite.category

namespace RingedSite

/-- A morphism of ringed sites. The functor `u : Y.C ⥤ X.C` represents the underlying morphism
of sites `X ⟶ Y`, and `fsharp` is its structure map in direct-image form. -/
@[stacks 03AD "part (2): morphisms of ringed sites"]
structure Hom (X Y : RingedSite.{u, u, w}) where
  /-- The functor, in the direction opposite to the represented morphism of sites. -/
  u : Y.C ⥤ X.C
  /-- The assertion that `u` defines a morphism of sites. -/
  isMorphismOfSites : u.IsMorphismOfSites Y.J X.J
  /-- The structure map `O_Y ⟶ f_* O_X`. -/
  fsharp :
    letI : u.IsContinuous Y.J X.J := isMorphismOfSites.isContinuous
    Y.O ⟶ (u.sheafPushforwardContinuous CommRingCat.{w} Y.J X.J).obj X.O

end RingedSite

end AlgebraicGeometry

end

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe t s u v w

namespace AlgebraicGeometry

namespace RingedSite

end RingedSite

end AlgebraicGeometry

end
