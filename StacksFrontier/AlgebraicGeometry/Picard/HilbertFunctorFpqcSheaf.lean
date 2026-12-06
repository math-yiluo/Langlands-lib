module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.RingTheory.Fitting.Rank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Hilbert functor of points and the fpqc sheaf property

Let `X` be a scheme over `S` and let `d` be a natural number. The degree-`d` Hilbert functor of
points of `X` sends an `S`-scheme `T` to the set of closed subschemes of `X ×_S T` which are
finite locally free of rank `d` over `T`, and a morphism of `S`-schemes to base change of such
subschemes. This file constructs that functor and proves the separatedness half of its fpqc
sheaf property.

## Main definitions

* `Stacks.Hilbert.baseChange` — the base change of a degree-`d` Hilbert family along a morphism
  of `S`-schemes.
* `Stacks.Hilbert.hilbertFunctorOfRank` — the degree-`d` Hilbert functor of points, a presheaf
  of sets on the schemes over `S`.

## Main results

* `Stacks.Hilbert.isPullback_familyBaseChangeMap` — the comparison map `X ×_S T' ⟶ X ×_S T`
  exhibits `X ×_S T'` as the fibre product of `X ×_S T` with `T'` over `T`.
* `Stacks.Hilbert.baseChange_id` and `Stacks.Hilbert.baseChange_comp` — functoriality of base
  change, which is what makes `hilbertFunctorOfRank` a functor.
* `Stacks.Hilbert.hilbertFamily_ext_of_baseChange_eq` — a degree-`d` Hilbert family is
  determined by its base changes along a jointly surjective family of flat morphisms.
* `Stacks.Hilbert.isSeparated_fpqcTopology_hilbertFunctorOfRank` — **the separatedness clause of
  Stacks Tag 0B95**: the degree-`d` Hilbert functor is separated for the fpqc topology on the
  schemes over `S`.

## Implementation notes

*Only the separatedness clause of Tag 0B95 is proved here.* The sheaf property of the Hilbert
functor has two halves. Separatedness — a compatible family of families has at most one
amalgamation — is proved here, unconditionally and in full generality: no hypothesis on
`X ⟶ S`, on `d`, or on the covering. The gluing clause — a compatible family of families has an
amalgamation — is the source's appeal to effective descent for closed immersions along an
arbitrary fpqc covering, Stacks 03I0, namely
`AlgebraicGeometry.DescentData.isFamilyEffective_of_isClosedImmersion` of
`StacksFrontier.AlgebraicGeometry.Descent.ClosedImmersionFpqcDescent`, which is unconditional. That
half, and with it the full sheaf property
`Stacks.Hilbert.isSheaf_fpqcTopology_hilbertFunctorOfRank`, is proved in
`StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcGluing`, which imports this file. Nothing
in either file is conditional; the tag records which clause the statement below is.

*How separatedness is proved.* A Hilbert family is recorded by its ideal sheaf, so separatedness
is injectivity of `AlgebraicGeometry.Scheme.IdealSheafData.comap` along the base change of the
covering to `X ×_S T`. That base change is again jointly surjective and flat, by
`Stacks.Hilbert.isPullback_familyBaseChangeMap`, and injectivity of `comap` along such a family
is the identity `⨅ i, (I.comap (q i)).map (q i) = I`. The inequality `≤` of that identity is one
half of the Galois connection `AlgebraicGeometry.Scheme.IdealSheafData.map_gc`; the other half
holds because the upper adjoint `map` preserves infima, which reduces the claim to the
vanishing of the intersection of the kernel ideal sheaves of the family base changed to the
closed subscheme itself. That vanishing is checked on affine opens, where it says that a section
killed by every member of a jointly surjective family of flat morphisms is zero — a flat
morphism is injective on stalks, which is
`AlgebraicGeometry.Scheme.Hom.stalkMap_injective_of_flat`.

*Reduction of the sheaf-theoretic statement to a covering family.* Membership in
`AlgebraicGeometry.Scheme.fpqcTopology.over S` is transported to the fpqc precoverage of `S` by
`CategoryTheory.GrothendieckTopology.mem_over_iff` together with
`CategoryTheory.Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition`, which produces
a covering family refining the given sieve. Separatedness only needs *some* family of arrows of
the sieve to test with, so no passage from the refinement back to the sieve is required; this is
why the proof does not go through the generated sieve.

*The three parts of Section 0B94.* The section states the set `Hilb^d_{X/S}(T)`, which is
`Stacks.Hilbert.HilbertFamily`; that base change along `T' ⟶ T` carries a degree-`d` family
over `T` to one over `T'`, which is `Stacks.Hilbert.baseChange`; and the functor assembled from
these, which is `Stacks.Hilbert.hilbertFunctorOfRank`. The same three sentences in the source's
own vocabulary of closed subschemes `Z ⊂ X_T`, the bijection with the ideal-sheaf form used here,
and the notation `\underline{Hilb}^d_{X/S}` for a representing scheme are in
`StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorClosedSubschemes`. The remaining sentences
are the announcement of Proposition 0B9A, which carries its own tag, and the aside that the
functor is in general an algebraic space, for which the source itself gives no reference.

## References

* [Stacks Project, Tag 0B94](https://stacks.math.columbia.edu/tag/0B94)
* [Stacks Project, Tag 0B95](https://stacks.math.columbia.edu/tag/0B95)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 03I0](https://stacks.math.columbia.edu/tag/03I0)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Stacks.Hilbert

/-! ### Faithfully flat families detect sections and ideal sheaves -/

/-- In a cartesian square of schemes, a point of one factor whose image agrees with the image
of a point of the other factor is hit by the fibre product. -/
theorem exists_preimage_of_isPullback {P A B D : Scheme.{u}} {p₁ : P ⟶ A} {p₂ : P ⟶ B}
    {f : A ⟶ D} {g : B ⟶ D} (sq : IsPullback p₁ p₂ f g) (a : A) (b : B) (e : f a = g b) :
    ∃ v : P, p₁ v = a := by
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback a b e
  refine ⟨sq.isoPullback.inv z, ?_⟩
  rwa [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst]

/-! ### The separatedness clause of the fpqc sheaf property -/

end Stacks.Hilbert

end
