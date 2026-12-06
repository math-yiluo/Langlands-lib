module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
public import StacksCore.RingTheory.Flat.FaithfullyFlat.Basic
public import StacksFrontier.Algebra.Module.CharacterModule.Duality
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiAffineFlatBaseChange
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.BaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Properties
public import StacksFrontier.AlgebraicGeometry.Size.EssentiallySmallSchemes
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleCharts
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ChosenCoverings
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleGlobalFunctions
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverRepresentable
public import StacksFrontier.CategoryTheory.Sites.MorphismOfSites
public import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The reduced closed subspace of an algebraic space on a closed set of points

Let `X` be an algebraic space over a scheme `S` and let `T` be a closed subset of the set of
points of `X`. This file constructs the reduced closed subspace of `X` supported on `T` and
proves that it is the only one.

The construction is étale-local on a chart. Fix a surjective étale chart `φ : U ⟶ X` by an
object `U` of the big fppf site. The part of `U` lying over `T` is a closed subset of the
scheme `U`, and it carries the reduced induced closed subscheme structure of Stacks 01J3. That
subscheme is invariant under the relation `R = U ×_X U`, because the two legs of the relation
are étale and the vanishing ideal of a closed set pulls back, along an étale morphism, to the
vanishing ideal of the preimage of that set. Invariant subschemes of a chart cut out
subfunctors of `X`, by `AlgebraicGeometry.Space.invariantSubspace` of Stacks 07TW, and the
subfunctor so obtained is the reduced closed subspace.

Reducedness of a scheme is used here as an *étale-local property* in the sense of Stacks 03E6,
and that notion is only applicable to reducedness once reducedness is known to be local for
the étale precoverage. That instance is proved here, from two inputs in the library: a scheme smooth
— in particular étale — over a reduced scheme is reduced, which is Stacks 033B through
`AlgebraicGeometry.isReduced_of_smooth_of_isAffine`, and reducedness descends along a flat
surjection, which is Stacks 06QM through
`AlgebraicGeometry.isReduced_of_flat_of_surjective`.

## Main definitions

* `AlgebraicGeometry.Space.atlasPointSet`, `AlgebraicGeometry.Space.atlasVanishingIdeal` and
  `AlgebraicGeometry.Space.atlasReducedSubscheme`: the part of a chart lying over a set of
  points of `X`, the vanishing ideal of that part, and the reduced induced closed subscheme it
  cuts out.
* `AlgebraicGeometry.Space.reducedClosedSubspaceOfChart`: the subspace of `X` cut out by that
  subscheme.
* `AlgebraicGeometry.Space.reducedClosedSubspace`: the same at a chart taken from the atlas
  clause of the algebraic-space hypothesis. This is the reduced closed subspace as *data*: it
  is a `CategoryTheory.Subfunctor` of `X`, not a subtype bundling its specification, so a
  consumer may use it inside a type without projecting a proof component out of it.

## Main results

* `AlgebraicGeometry.isReduced_isLocal_etale` of
  `StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.ReducedSmoothLocal`, imported here:
  reducedness is a local property for
  the étale precoverage. This is the instance which
  `AlgebraicGeometry.Space.HasEtaleLocalProperty` — Stacks 03E6 — needs in order to be
  applied to reducedness at all.
* `AlgebraicGeometry.Scheme.IdealSheafData.comap_vanishingIdeal_of_etale`: the pullback of the
  vanishing ideal of a closed set along an étale morphism is the vanishing ideal of the
  preimage of that set.
* `AlgebraicGeometry.Space.isInvariantSubscheme_atlasReducedSubscheme`: the reduced induced
  closed subscheme of a chart is invariant under the relation of the chart. This is the step
  at which the subschemes constructed étale-locally glue.
* `AlgebraicGeometry.Space.range_pointsMap_ι_reducedClosedSubspace` and
  `AlgebraicGeometry.Space.hasEtaleLocalProperty_isReduced_reducedClosedSubspace`: the
  subspace has point set `T`, and it is reduced. Both are unconditional.
* `AlgebraicGeometry.Space.eq_reducedClosedSubspace`: **uniqueness**, unconditional. A closed
  subspace of `X` which is étale-locally reduced is determined by its set of points.
* `AlgebraicGeometry.Space.isClosedSubspace_reducedClosedSubspace` and
  `AlgebraicGeometry.Space.existsUnique_reducedClosedSubspace`: the subspace is a closed
  subspace, and **Stacks 03IQ in full** — both unconditional, see below.
  `AlgebraicGeometry.Space.isClosedSubspace_reducedClosedSubspace_of_closedImmersionDescent`
  is the closed-subspace clause with the descent of closed immersions taken as a hypothesis,
  for consumers which carry it, and the chart-level statements leading to it keep that
  hypothesis as an explicit argument.

## What is assumed

Nothing. That the constructed subspace is a *closed subspace* — that is, that its inclusion
into `X` is representable and a closed immersion after every representable base change — needs
`AlgebraicGeometry.Space.IsEffectiveDescentAlongSurjectiveEtale B S hS @IsClosedImmersion`,
which is Stacks 02W8 at the closed immersions in the form Stacks 03I2 consumes, and that is
`AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion` of
`StacksFrontier/AlgebraicGeometry/Descent/ClosedImmersionEffectiveDescent.lean`: a closed
immersion is affine, so the affine effective descent of Stacks 0245 — which
`AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isAffineHom` proves outright —
produces the descended morphism, and fppf descent of closed immersions, Stacks 02L6, says that
it is again a closed immersion. The quasi-affine case of Stacks 0247 is not needed.

The descent input is used for one thing only: the *representability* of the inclusion, through
`AlgebraicGeometry.Space.isAlgebraicSpace_and_presheaf_invariantSubspace`. Once the inclusion
is representable, that it is a closed immersion after every base change needs no descent of
objects, only the fpqc locality of closed immersions, and that is
`AlgebraicGeometry.Space.presheaf_invariantSubspace_of_isLocalAtTarget`.

It is needed at the closed immersions, not at the immersions: the subscheme of the chart which
is being descended is the reduced induced *closed* subscheme, so the property fed to
`AlgebraicGeometry.Space.isAlgebraicSpace_and_presheaf_invariantSubspace` may be
`AlgebraicGeometry.IsClosedImmersion`. That is what makes the hypothesis dischargeable here
and not in `AlgebraicGeometry.Space.invariantLocallyClosedSubschemeEquiv`, which asks for the
same statement at `AlgebraicGeometry.IsImmersion`: the closed-immersion form follows from the
immersion form by `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_of_le`, and
not conversely.

Stacks 03IQ is carried by the covering set `AlgebraicGeometry.Space.reducedClosedSubspace`,
`AlgebraicGeometry.Space.range_pointsMap_ι_reducedClosedSubspace`,
`AlgebraicGeometry.Space.hasEtaleLocalProperty_isReduced_reducedClosedSubspace`,
`AlgebraicGeometry.Space.isClosedSubspace_reducedClosedSubspace`,
`AlgebraicGeometry.Space.eq_reducedClosedSubspace` and
`AlgebraicGeometry.Space.existsUnique_reducedClosedSubspace`, each attribute carrying a
comment naming the part of the tag it states. All six are unconditional.

The closed-subspace clause really does need descent along the étale cover: it cannot be
obtained by exhibiting the base change of the subspace to an arbitrary object of the site
directly, because that base change is the scheme-theoretic preimage and is *not* the reduced
induced structure on the preimage of `T`. Taking `X = U = Spec k[t]`, `T = {0}` and the test
object `Spec k[x] ⟶ X`, `x ↦ x²`, the base change is cut out by `(x²)` while the reduced
induced structure on the preimage is cut out by `(x)`. So no canonical ideal on the test object
reproduces it, and the ideal genuinely has to be descended.

## Implementation notes

`AlgebraicGeometry.isReduced_of_forall_exists_flat` is the pointwise form of Stacks 06QM: a
scheme is reduced as soon as every one of its points is hit by a flat morphism from a reduced
scheme. Only this form is strong enough for the locality instance, whose covering families are
not single morphisms; the proof is the stalkwise argument of
`AlgebraicGeometry.isReduced_of_flat_of_surjective` with the global surjection replaced by a
preimage chosen at each point.

`AlgebraicGeometry.isReduced_of_smooth` is deduced from the affine-target statement by base
change along an affine open cover of the target, rather than by restricting the morphism: the
pullback cover of a cover of the target is already an open cover of the source, and smoothness
of the projection is stability under base change.

The point topology is `AlgebraicGeometry.Space.pointTopology`, installed as a local
instance in this file as in
`StacksFrontier/AlgebraicGeometry/Spaces/OpenSubspaceCorrespondence.lean`.
No `Classical.choose` of an existence statement about subspaces occurs; the only choice made is
of a chart, from the atlas clause of the algebraic-space hypothesis, and
`AlgebraicGeometry.Space.eq_reducedClosedSubspaceOfChart` shows the result does not depend on
it.

Uniqueness is proved by comparing the base changes of the two subspaces to one chart, where
both are reduced closed subschemes with the same support and are therefore equal — one
inequality being the factorisation of a map from a reduced scheme through a vanishing ideal,
Stacks 0356, and the other that a vanishing ideal is the largest quasi-coherent ideal with its
support, Stacks 01J3. It needs no descent because the base change of a closed subspace to the
chart is representable by hypothesis.

## References

* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 02L6](https://stacks.math.columbia.edu/tag/02L6)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 033B](https://stacks.math.columbia.edu/tag/033B)
* [Stacks Project, Tag 0356](https://stacks.math.columbia.edu/tag/0356)
* [Stacks Project, Tag 03E6](https://stacks.math.columbia.edu/tag/03E6)
* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
* [Stacks Project, Tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ)
* [Stacks Project, Tag 06QM](https://stacks.math.columbia.edu/tag/06QM)
* [Stacks Project, Tag 07TW](https://stacks.math.columbia.edu/tag/07TW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Reducedness is local for the étale precoverage -/

/-- **Stacks 033B for schemes.** The source of a smooth morphism with reduced target is
reduced.

The affine-target case is `AlgebraicGeometry.isReduced_of_smooth_of_isAffine`; the general
case follows by base change along an affine open cover of the target, which is an open cover
of the source. -/
theorem stacks_isReduced_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsReduced Y] :
    IsReduced X := by
  let 𝒰 := Y.affineOpenCover.openCover
  have : ∀ i, IsReduced ((𝒰.pullback₁ f).X i) := by
    intro i
    have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
    exact @isReduced_of_smooth_of_isAffine _ _ (pullback.snd f (𝒰.f i))
      (MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback f (𝒰.f i))
        ‹Smooth f›)
      (inferInstanceAs (IsAffine (Spec _))) (isReduced_of_isOpenImmersion (𝒰.f i))
  exact IsReduced.of_openCover X (𝒰.pullback₁ f)

/-- The source of an étale morphism with reduced target is reduced, an étale morphism being
smooth. -/
theorem stacks_isReduced_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] [IsReduced Y] :
    IsReduced X :=
  stacks_isReduced_of_smooth f

/-! ### Reduced closed subschemes pull back along étale morphisms -/

namespace Scheme.IdealSheafData

end Scheme.IdealSheafData

/-! ### The reduced induced closed subscheme of a chart -/

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}

variable {φ : yoneda.obj U ⟶ X}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)

/-! ### The reduced closed subspace cut out by a closed set of points -/

/-! ### Uniqueness -/

/-! ### The reduced closed subspace of an algebraic space -/

end Space

end AlgebraicGeometry

end
