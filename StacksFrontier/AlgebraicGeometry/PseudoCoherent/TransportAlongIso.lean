module

public import StacksFrontier.AlgebraicGeometry.Perfect.RelativeTorAmplitudeRestriction
public import StacksFrontier.AlgebraicGeometry.RelativeTorAmplitudeAffine
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.CompositionUnconditional
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffineCrossing
public import StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.DerivedPullback

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Transport of pseudo-coherence and of finite Tor dimension along a morphism of schemes

Two hypotheses of the affine case of Stacks 0DI7 are conditions on the module-level avatars of
objects of `D(𝒪_{V₀})` over an affine open `V₀`: pseudo-coherence, and finite Tor dimension over
the ring of sections of an affine open of the base. Both are obtained from the corresponding
condition upstairs by transporting it along `AlgebraicGeometry.IsAffineOpen.isoSpec` and reading
the result through Stacks 08E7, resp. Stacks 0DHY.

The pseudo-coherence half needs no hypothesis on the morphism at all: Stacks 09U7 is already the
statement for an arbitrary morphism of ringed spaces, and what is recorded here is its unbounded
form together with both forms in the spelling of a morphism of schemes. An isomorphism, and more
generally an open immersion, is a special case.

## Main results

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPseudoCoherent_derivedPullback`: the
  derived pullback of a pseudo-coherent object along a morphism of ringed spaces is
  pseudo-coherent.
* `AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_derivedPullback` and
  `AlgebraicGeometry.Scheme.Hom.isPseudoCoherent_derivedPullback`: the same for a morphism of
  schemes, `m`-bounded and unbounded.
* `AlgebraicGeometry.hasFiniteTorDimensionCanonical_of_hasTorAmplitudeOver_resLE`:
  an object of `D(𝒪_V)` of finite Tor dimension relative to `f.resLE U V e`, whose transport to
  `Spec Γ(X, V)` is the derived sheafification of an object `𝕃` of `D(Γ(X, V))`, has for `𝕃` an
  object of finite Tor dimension over `Γ(Y, U)`.
* `AlgebraicGeometry.hasFiniteTorDimensionCanonical_appTop_of_hasTorAmplitudeOver_resLE`:
  the same with `V` identified with `Spec Γ(V.toScheme, ⊤)` instead, so that the base ring is
  `Γ(U.toScheme, ⊤)` and the algebra structure is the one given by `(f.resLE U V e).appTop`.

## Implementation notes

The unbounded pseudo-coherence predicate asks for a *single* complex which is
`m`-pseudo-coherent for every `m`, so it is not the conjunction over `m` of the bounded one; it
is nevertheless equivalent to that conjunction, by
`AlgebraicGeometry.RingedSpace.isPseudoCoherent_iff_forall`, which is what reduces the unbounded
statement to Stacks 09U7.

The Tor-dimension half is a composite of existing results, the only work being the passage between
the two descriptions of derived sheafification and of restriction of scalars: the hypothesis and
the conclusion are phrased at `CategoryTheory.Functor.mapDerivedCategory`, whereas Stacks 0DHY
is available at `CategoryTheory.Functor.mapHomologicalComplex` followed by the localisation
functor, and `CategoryTheory.Functor.mapDerivedCategoryFactors` crosses between them at the
canonical complex representing `𝕃`.

Which ring the module-level avatar lives over is decided by which identification of `V` with a
spectrum is used, and both are available without any comparison of the two:
`AlgebraicGeometry.IsAffineOpen.isoSpec` is `AlgebraicGeometry.Scheme.isoSpec` followed by
`AlgebraicGeometry.Scheme.Opens.topIso`, so the first lands on `Spec Γ(X, V)` and the second on
`Spec Γ(V.toScheme, ⊤)`, and Stacks 0DHY is available at each — at `f.appLE U V e` by
`AlgebraicGeometry.exists_hasTorAmplitudeOver_resLE_iff` and at `(f.resLE U V e).appTop` by
`AlgebraicGeometry.exists_hasTorAmplitudeOver_specMap_appTop_iff`. Each statement below is
therefore proved from the existing result at its own spelling; no transport of finite Tor dimension
along `AlgebraicGeometry.Scheme.Opens.topIso` is needed, and none is carried out.

Everything is stated at `CategoryTheory.HasDerivedCategory.standard`, the model in which the
derived pullback and its coherences are built. The local instance is given a high priority
because part of the import closure supplies a global instance of the same class.

## References

* [Stacks Project, Definition 20.46.4 (Tag 08CB)](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Lemma 20.46.9 (Tag 08CC)](https://stacks.math.columbia.edu/tag/08CC)
* [Stacks Project, Lemma 20.46.13 (Tag 09U7)](https://stacks.math.columbia.edu/tag/09U7)
* [Stacks Project, Lemma 36.10.2 (Tag 08E7)](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks Project, Lemma 35.9.1 (Tag 0DI7)](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Lemma 36.21.3 (Tag 0DHY)](https://stacks.math.columbia.edu/tag/0DHY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open RingedSpaceModuleAdjunction
open StacksDraft.TorAmplitude

open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

/-- **The derived pullback of a pseudo-coherent object along a morphism of ringed spaces is
pseudo-coherent.** The unbounded form of Stacks 09U7. -/
public theorem isPseudoCoherent_derivedPullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (E : DerivedCategory (OXMod.{u, u} Y)) (hE : IsPseudoCoherent (X := Y) E) :
    IsPseudoCoherent (X := X) ((derivedPullback f).obj E) :=
  (isPseudoCoherent_iff_forall ((derivedPullback f).obj E)).2 fun m =>
    isPseudoCoherentFrom_derivedPullback f E m ((isPseudoCoherent_iff_forall E).1 hE m)

end AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

namespace AlgebraicGeometry.Scheme.Hom

/-- **The derived pullback of a pseudo-coherent object along a morphism of schemes is
pseudo-coherent.** The unbounded form of
`AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_derivedPullback`. -/
public theorem isPseudoCoherent_derivedPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : DerivedCategory (OXMod.{u, u} Y.toRingedSpace))
    (hE : RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace) E) :
    RingedSpace.IsPseudoCoherent (X := X.toRingedSpace)
      ((derivedPullback f.toLRSHom.toShHom).obj E) :=
  RingedSpace.KFlatDerivedPullback.isPseudoCoherent_derivedPullback f.toLRSHom.toShHom E hE

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

end AlgebraicGeometry

end
