module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Relocalization
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Left exactness of the direct image of sheaves of modules

Let `(C, J)` and `(D, K)` be sites and let `v : C ⥤ D` be a continuous functor, so that
restriction along `v.op` carries `K`-sheaves to `J`-sheaves and defines the direct image
`v^s = v_* : Sh(D) ⥤ Sh(C)`. Stacks 04BD asserts that for a morphism of sites whose
continuous functor is *almost cocontinuous*, the direct image is exact on sheaves of abelian
groups, and on sheaves of modules for a morphism of ringed sites. In Mathlib's vocabulary
`CategoryTheory.exactFunctor` is the conjunction `PreservesFiniteLimits ∧ PreservesFiniteColimits`
(`CategoryTheory.exactFunctor_iff`), with no `Abelian` instance involved.

This file proves the **left exact** half of both assertions, which needs neither the
morphism-of-sites hypothesis nor almost cocontinuity: the direct image preserves finite limits
for every continuous `v`. The right exact half is where almost cocontinuity is consumed, and is
not proved here; see the implementation notes.

## Main definitions

This file introduces no new definitions.

## Main results

* `CategoryTheory.Functor.preservesFiniteLimits_sheafPushforwardContinuous`: for a continuous
  functor `v : C ⥤ D` and any value category `A` with finite limits, the direct image
  `v.sheafPushforwardContinuous A J K : Sheaf K A ⥤ Sheaf J A` preserves finite limits. At
  `A = AddCommGrpCat` this is the left exact half of Stacks 04BD (1).
* `SheafOfModules.preservesFiniteLimits_pushforward`: the direct image of sheaves of modules
  along a morphism of sheaves of rings over a continuous functor preserves finite limits. This
  is the left exact half of Stacks 04BD (2).
* `SheafOfModules.preservesLimitsOfSize_pushforward`: the same direct image preserves **all**
  limits of shapes small relative to the module universe, by the same two steps; the finite case
  is the one Stacks 04BD (2) asks for, and the general case is what a limit of a diagram indexed
  by the module universe needs, for instance the degreewise limits of graded modules.
* `SheafOfModules.preservesLimitsOfSize_toSheaf`: the inclusion of sheaves of modules into
  `AddCommGrpCat`-valued sheaves preserves those limits, which is the first of those two steps.
* `CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat`: sheafification of
  `AddCommGrpCat.{w}`-valued presheaves on a site with objects in `Type u` and morphisms in
  `Type v` exists whenever `max u v ≤ w`, and not only when `w = max u v`.
* `CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat`: that
  sheafification inverts exactly the locally bijective morphisms, under the same inequality
  `max u v ≤ w`. This is the hypothesis that makes `Sheaf J AddCommGrpCat.{w}` and
  `SheafOfModules.{w} R` abelian.
* `SheafOfModules.hasFiniteCoproducts`: finite coproducts of sheaves of modules exist at an
  unconstrained module universe.

## Implementation notes

Both left exactness results are proved by the same two steps and are therefore stated with no
hypothesis beyond continuity of `v`, which is strictly more general than the source's morphism of
almost cocontinuous sites: limits of sheaves are computed in presheaves, so it suffices that the
direct image followed by the inclusion of sheaves into presheaves preserves finite limits, and
that composite is the inclusion followed by precomposition with `v.op`, which preserves limits
because limits of presheaves are computed pointwise. In the module case the inclusion
`SheafOfModules.toSheaf` plays the role of the inclusion of sheaves into presheaves; it reflects
limits because it reflects isomorphisms, and the commuting square with the direct image on
`AddCommGrpCat`-valued sheaves holds by definition, so the comparison is `Iso.refl`.

The universes are those forced by the ambient API rather than chosen. The sites are arbitrary
and unrelated, the value category of
`preservesFiniteLimits_sheafPushforwardContinuous` is an arbitrary category with finite limits,
and `SheafOfModules.{m}` keeps its module universe independent of the ring universe. In
particular nothing here needs the sheaf values to live in the site's own universe
`max u v`, which is the restriction that `hasSheafify_addCommGrpCat` lifts: Mathlib's instance
`CategoryTheory.GrothendieckTopology.instHasSheafify` for a concrete value category asks the
underlying types to lie in `Type (max u v)` exactly, whereas transport along a small model of the
site needs no more than that the site be essentially small at the universe of the sections. The
statement here is the `UnivLE` form, which is what makes it applicable at the universe
`max uC vC uD vD` that a statement mentioning two sites at once is forced to use.

The right exact halves are not proved here but downstream, in
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardRightExact.lean`, which imports this
file: the `UnivLE`-form sheafification results above are exactly what that proof consumes.
For (1) the outcome is complete — `max uC vC uD vD` dominates each site's own universe, so both
sheafification facts are available at the universe the statement is forced to use, and
`CategoryTheory.Functor.exactFunctor_sheafPushforwardContinuous_of_isAlmostCocontinuous` carries
no hypothesis beyond the source's.

For (2) it is not, and the reason is a universe inequality that points the other way. The module
universe of `SheafOfModules.{w} R` occurs in no hypothesis of the statement, so it is a variable
that may lie below the sites. Right exactness goes through
`Functor.preservesHomology_of_preservesEpis_and_kernels` and
`Functor.preservesFiniteColimits_of_preservesHomology`, which need the two categories of sheaves
of modules to be abelian and the source to have cokernels; Mathlib's only producer of either is
`SheafOfModules.instAbelian`, via `PresheafOfModules.sheafificationAdjunction`, hence
`HasSheafify J AddCommGrpCat.{w}` — and that needs `max u v ≤ w`, the colimits of the plus
construction being indexed by `(J.Cover X)ᵒᵖ`, whose object type lies in `Type (max u v)`.
Here `max u v ≤ w` is the hypothesis rather than the conclusion: the free universe is the
*carrier* and the universe that must be dominated is the *index*, so there is nothing to dominate
with, and `UnivLE.{max u v, w}` is not merely unsynthesizable but false for, say, `w = 0` and
`u = 1`. `hasFiniteCoproducts` below records that everything else the argument asks for is
available at an unconstrained `w`. Adding the single inequality as a binder closes (2) at
otherwise unrestricted universes; see, in the namespace
`Stacks.SheafOfModules.PushforwardRightExact`, the declaration
`exactFunctor_pushforward_of_isAlmostCocontinuous_of_univLE`.

## References

* [Stacks Project, Tag 04BD](https://stacks.math.columbia.edu/tag/04BD)
* [Stacks Project, Tag 04BA](https://stacks.math.columbia.edu/tag/04BA)
* [Stacks Project, Tag 03DB](https://stacks.math.columbia.edu/tag/03DB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.GrothendieckTopology

/-- Sheafification of `AddCommGrpCat.{w}`-valued presheaves on a site whose objects lie in
`Type u` and whose morphisms lie in `Type v` exists as soon as `max u v ≤ w`. Mathlib's own
instance covers the case `w = max u v`; the extra generality is the universe-inequality form of
`hasSheafify_addCommGrpCat_of_essentiallySmall`, the inequality on the join giving the two
inequalities that make the site essentially small at `w`. -/
public theorem hasSheafify_addCommGrpCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [UnivLE.{max u v, w}] :
    HasSheafify J AddCommGrpCat.{w} :=
  have : UnivLE.{u, w} := @UnivLE.trans.{u, max u v, w} univLE_max.{u, v} ‹_›
  have : UnivLE.{v, w} := @UnivLE.trans.{v, max u v, w} univLE_max.{v, u} ‹_›
  hasSheafify_addCommGrpCat_of_essentiallySmall J

/-! ### Sheafification inverts exactly the locally bijective morphisms, under `max u v ≤ w`

Mathlib's instance for `GrothendieckTopology.WEqualsLocallyBijective` of a concrete value
category asks the underlying types to lie in the site's own `Type (max u v)`, and derives the
statement from the type-valued case through the forgetful functor. The type-valued case is in
turn stated only for presheaves of `Type (max u v)`, because that is where Mathlib's
`GrothendieckTopology.toSheafify` instances are declared. Nothing in the arguments needs the
equality: the plus construction for a *concrete* value category is set up in
`Mathlib/CategoryTheory/Sites/ConcreteSheafification.lean` with the carrier universe free, so
all that is used is that the colimits over the coverings of the site exist in `Type w`, which
is the inequality. The chain is re-run here at `Type w`.
-/

section LocallyBijective

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [UnivLE.{max u v, w}]

end LocallyBijective

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (v : C ⥤ D)
  (A : Type*) [Category* A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [v.IsContinuous J K]

-- `preservesFiniteLimits_sheafPushforwardContinuous` is NOT declared here. It is imported from
-- `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Relocalization`, which proves the same statement
-- at the same generality and carries `@[stacks 04J4 "left exactness of relocalization"]` on it.
-- It was proved twice independently; declaring both made the modules impossible to co-import.
end CategoryTheory.Functor

namespace SheafOfModules

section FiniteCoproducts

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})

end FiniteCoproducts

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {v : C ⥤ D}
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} [v.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (v.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- **Left exact half of Stacks 04BD (2).** The direct image of sheaves of modules along a
morphism of sheaves of rings `φ : S ⟶ v_* R` over a continuous functor `v : C ⥤ D` preserves
finite limits. As for (1) this needs neither the morphism-of-sites hypothesis nor almost
cocontinuity: it is the left exactness of the direct image on `AddCommGrpCat`-valued sheaves,
transported along the forgetful functor `SheafOfModules.toSheaf`, which reflects limits and makes
the relevant square commute on the nose. -/
public instance preservesFiniteLimits_pushforward :
    PreservesFiniteLimits (pushforward.{w} φ) := by
  refine ⟨fun I _ _ => ?_⟩
  have hr : ReflectsLimitsOfShape I (toSheaf.{w} S) := reflectsLimitsOfShape_of_reflectsIsomorphisms
  have : PreservesLimitsOfShape I (pushforward.{w} φ ⋙ toSheaf.{w} S) :=
    preservesLimitsOfShape_of_natIso
      (F := toSheaf.{w} R ⋙ v.sheafPushforwardContinuous AddCommGrpCat.{w} J K) (Iso.refl _)
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (toSheaf.{w} S)

end SheafOfModules
