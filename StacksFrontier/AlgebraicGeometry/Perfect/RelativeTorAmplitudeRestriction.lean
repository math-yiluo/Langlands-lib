module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkMateComp
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.DerivedStalk
public import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeStalk
public import StacksFrontier.AlgebraicGeometry.Perfect.DerivedStalk.DerivedPullback
public import StacksFrontier.AlgebraicGeometry.RingedSpace.Flat
public import StacksFrontier.Homology.ExtendScalars.Flat
public import StacksFrontier.Homology.KFlat.BaseChange
public import StacksFrontier.Homology.TensorComplex.TensorUnitIso
public import StacksFrontier.Homology.TorAmplitude.CompositionCanonical
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.CompositionUnconditional
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentTriangle
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictPseudoCoherent
public import StacksFrontier.Algebra.Homology.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Restriction to an open and shifting preserve the hypotheses on `K₀` and `L₀`

Stacks 0DHX is read at a pair `(K₀, L₀)` of objects of the derived category of the fixed stage,
with `K₀` pseudo-coherent and `L₀` of finite Tor dimension over the base. The induction of Stacks
08DR which reduces Stacks 0DI7 to that affine input moves the pair twice: it restricts both
objects to an open subscheme of the fixed stage, and — because the Mayer--Vietoris step is a five
lemma, which at degree `n` consumes degrees `n ± 1` — it shifts the second object by an arbitrary
integer. This file shows both hypotheses survive both moves.

Tor amplitude over the base is stalkwise, and the stalk maps of an open immersion are
isomorphisms; that is what makes restriction along an open immersion cheaper than a general base
change, which needs a cartesian square and Tor independence
(`AlgebraicGeometry.derivedPullback_hasTorAmplitudeOver`). Shifting a cochain complex by `n`
reindexes its terms, so an amplitude interval `[a, b]` becomes `[a - n, b - n]`: the predicate
records the interval, not merely its finiteness, so the shift statements carry that bookkeeping.

## Main results

* `AlgebraicGeometry.hasTorAmplitudeOver_derivedPullback_of_isOpenImmersion`: Tor amplitude over
  the base is inherited by the derived pullback along an open immersion, over the composed base
  morphism.
* `AlgebraicGeometry.hasTorAmplitudeOver_shift`: Tor amplitude in `[a, b]` over the base becomes
  Tor amplitude in `[a - n, b - n]` after shifting by `n`, for every integer `n`, positive or
  negative.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherent_derivedRestrictModules`: pseudo-coherence,
  in the unbounded sense, is inherited by the derived restriction to an open subspace.
* `AlgebraicGeometry.RingedSpace.IsPseudoCoherent.shift` and
  `StacksDraft.PseudoCoherence.IsPseudoCoherent.shift`: pseudo-coherence in the unbounded sense
  is stable under shifting, on a ringed space and over a ring.
* `StacksDraft.TorAmplitude.hasTorAmplitudeCanonicalLift_shift` and
  `StacksDraft.TorAmplitude.hasTorAmplitudeCanonicalLift_restrictScalars_extendScalars`: the two
  ring-level transfers the geometric statements rest on.
* `ModuleCat.extendRestrictScalarsSelfIso`: extending and then restricting scalars along a ring
  isomorphism is the identity functor.

## Implementation notes

`ModuleCat.extendRestrictScalarsSelfIso` and `ModuleCat.extendRestrictScalarsCompIso` belong
upstream next to `ModuleCat.restrictExtendScalarsSelfIso`, which is the opposite composite; they
are carried here because that file is outside the subtree this module was written in.

The transfer at a stalk is stated as a lemma about three abstract ring maps `σ`, `ρ`, `τ` with
`τ = ρ ∘ σ` rather than about the stalk maps themselves. The reason is that `(j ≫ f).base y` and
`f.base (j.base y)` are definitionally but not reducibly equal, so a goal which mentions both
spellings of the base ring is not type-correct at `instances` transparency and the `Additive`
instances of `CategoryTheory.Functor.mapHomologicalComplexCompIso` fail to synthesize. Taking
the rings abstractly pays that crossing once, in the application.

The proof of the restriction statement follows `derivedPullback_hasTorAmplitudeOver` step for
step: a K-flat representative is chosen, on which derived pullback is degreewise pullback
(`Stacks.Cohomology.derivedPullbackIsoPullbackOfKFlat`), and the relative stalk complex of the
degreewise pullback at `y` is identified with the one downstairs at `j(y)`. K-flatness is used
only for that first identification — the stalk step needs no flatness, because
`Stacks.ModuleSkyscraper.pullbackStalkIso` turns the stalk of the pullback into an extension of
scalars along `j.stalkMap y`, which an open immersion makes invertible.

The pseudo-coherence statements are the unbounded forms of the `m`-bounded ones:
`AlgebraicGeometry.RingedSpace.IsPseudoCoherent` asks for *one* complex representative which is
`m`-pseudo-coherent for every `m`, so it is not the conjunction over `m` of
`AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom` and does not follow formally from it. They
are stated for `AlgebraicGeometry.RingedSpace.derivedRestrictModules`, the spelling of the
`m`-bounded statements; the identification of that functor with derived pullback along the open
immersion is a separate comparison.

## References

* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Tag 0C0V](https://stacks.math.columbia.edu/tag/0C0V)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 064Q](https://stacks.math.columbia.edu/tag/064Q)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open StacksDraft.TorAmplitude

universe d d' v u

/-! ### Extension and restriction of scalars along a ring isomorphism -/

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S]

end ModuleCat

section Standard

attribute [local instance] HasDerivedCategory.standard

/-! ### Tor amplitude of a single complex of modules -/

namespace StacksDraft.TorAmplitude

end StacksDraft.TorAmplitude

/-! ### Pseudo-coherence over a ring under shifting -/

namespace StacksDraft.PseudoCoherence

end StacksDraft.PseudoCoherence

/-! ### Restriction of Tor amplitude over the base along an open immersion -/

namespace AlgebraicGeometry

variable {X S V : Scheme.{u}} (f : X ⟶ S) (j : V ⟶ X)

variable [IsOpenImmersion j]

/-! ### Tor amplitude over the base under shifting -/

end AlgebraicGeometry

end Standard

/-! ### Pseudo-coherence on a ringed space, unbounded -/

namespace AlgebraicGeometry.RingedSpace

open StrictlyPerfect

variable {X : RingedSpace.{u, u}}

/-- **The restriction of a pseudo-coherent complex to an open subspace is pseudo-coherent.** The
unbounded form of `AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_restrictComplex`. -/
public theorem isPseudoCoherentComplex_restrictComplex
    (K : CochainComplex (OXMod.{u, u} X) ℤ) (hK : IsPseudoCoherentComplex K)
    (W : Opens X.carrier) : IsPseudoCoherentComplex (restrictComplex K W) :=
  fun m => isPseudoCoherentComplexFrom_restrictComplex K m (hK m) W

variable [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- **The derived restriction of a pseudo-coherent object to an open subspace is
pseudo-coherent.** The unbounded form of
`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_derivedRestrictModules`: a pseudo-coherent
complex representing `E` restricts to a pseudo-coherent complex, and it represents the derived
restriction of `E`. -/
public theorem isPseudoCoherent_derivedRestrictModules
    [∀ V : Opens X.carrier,
      HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict V.isOpenEmbedding))]
    (E : DerivedCategory (OXMod.{u, u} X)) (hE : IsPseudoCoherent E) (W : Opens X.carrier) :
    IsPseudoCoherent ((derivedRestrictModules X W).obj E) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  exact ⟨restrictComplex K W, isPseudoCoherentComplex_restrictComplex K hK W,
    ⟨(derivedRestrictModulesObjQIso X W K).symm ≪≫ (derivedRestrictModules X W).mapIso e⟩⟩

end AlgebraicGeometry.RingedSpace

end
