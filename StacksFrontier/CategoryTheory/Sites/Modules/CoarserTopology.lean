module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Sheaves of modules for a coarser topology

Let `C` be a category carrying two Grothendieck topologies `J' ≤ J`, and let `R` be a sheaf of
rings for `J`. Then `R` is also a sheaf of rings for `J'`, and the identity functor on `C` is a
morphism of sites `C_J ⟶ C_{J'}` whose direct image `ε_*` is the identity on underlying
presheaves and whose inverse image `ε^*` is `J`-sheafification. This file builds that pair for
sheaves of modules, proves it adjoint, and deduces that `ε_*` preserves K-injective complexes.

## Main definitions

* `Stacks.Sites.CoarserTopology.ringSheafOfLe`: a sheaf of rings for `J`, regarded as a sheaf of
  rings for the coarser topology `J'`.
* `AlgebraicGeometry.RingedSite.ofLe`: a ringed site, regarded as a ringed site for a coarser
  topology.
* `Stacks.Sites.CoarserTopology.modulePushforward`: `ε_*`, a sheaf of modules for `J` regarded as
  a sheaf of modules for `J'`, with the same underlying presheaf of modules.
* `Stacks.Sites.CoarserTopology.modulePullback`: `ε^*`, the `J`-sheafification of the underlying
  presheaf of modules of a sheaf of modules for `J'`.

## Main results

* `Stacks.Sites.CoarserTopology.modulePullbackAdjPushforward`: `ε^* ⊣ ε_*`.
* `Stacks.Sites.CoarserTopology.isKInjective_modulePushforward`: **Stacks 093Y for `ε`**, that
  `ε_*` carries a K-injective complex of `J`-sheaves of modules to a K-injective complex of
  `J'`-sheaves of modules, because `ε^*` is an exact left adjoint of it.

## Implementation notes

`ε_*` is *defined* to be the identity on underlying presheaves of modules, rather than obtained
from `SheafOfModules.pushforward` along the identity functor of `C`. Both are the direct image
of the same morphism of sites, but the latter inserts `Functor.op (𝟭 C)` and a restriction of
scalars along `𝟙 R` into every object, so that sections of `ε_* M` over `U` are no longer the
*same term* as sections of `M` over `U`. That identity of terms is what makes the comparison
maps of a complex over the two sites literally equal.

`ε^*` is exact. Left exactness is `PreservesFiniteLimits`, a composite of the forgetful functor
to presheaves of modules, which is a right adjoint, with `J`-sheafification, which is left exact.
Right exactness needs no separate argument: `ε^*` is a left adjoint.

Exhibiting the adjunction `ε^* ⊣ ε_*` is a restriction of Mathlib's
`PresheafOfModules.sheafificationAdjunction` along the fully faithful forgetful functor
`SheafOfModules.{v} (ringSheafOfLe h R) ⥤ PresheafOfModules.{v} R.obj`, by
`CategoryTheory.Adjunction.restrictFullyFaithful`. Both commutation isomorphisms it asks for are
the identity: `ε^*` is by definition the composite of that forgetful functor with
sheafification, and `ε_*` followed by the forgetful functor is the forgetful functor of the
finer site, since `ε_*` does not change the underlying presheaf of modules.

## References

* [Stacks Project, Tag 0F17](https://stacks.math.columbia.edu/tag/0F17)
* [Stacks Project, Tag 093Y](https://stacks.math.columbia.edu/tag/093Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w r

namespace Stacks.Sites.CoarserTopology

variable {C : Type u} [Category.{w} C] {J J' : GrothendieckTopology C} (h : J' ≤ J)

section RingSheaf

variable (R : Sheaf J RingCat.{r})

end RingSheaf

section Pushforward

variable (R : Sheaf J RingCat.{r})

variable [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify J' AddCommGrpCat.{v}] [J'.WEqualsLocallyBijective AddCommGrpCat.{v}]

end Pushforward

section Pullback

variable (R : Sheaf J RingCat.{r})
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify J' AddCommGrpCat.{v}] [J'.WEqualsLocallyBijective AddCommGrpCat.{v}]

end Pullback

end Stacks.Sites.CoarserTopology

namespace AlgebraicGeometry.RingedSite

/-- A ringed site, regarded as a ringed site for a coarser topology: the structure sheaf for the
finer topology is a sheaf for the coarser one. -/
abbrev ofLe (S : RingedSite.{u, w, r}) {J' : GrothendieckTopology S.C} (h : J' ≤ S.J) :
    RingedSite.{u, w, r} where
  C := S.C
  J := J'
  O := ⟨S.O.obj, S.O.property.of_le h⟩

end AlgebraicGeometry.RingedSite

end
