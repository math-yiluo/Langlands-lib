module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import StacksFrontier.Topology.Sheaves.ClosedImmersion.AbelianPushforwardExact
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.Composition
import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ExactFunctorDerivedHomology
import StacksFrontier.Topology.Sheaves.Modules.SupportSection
public import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution
public import StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.DerivedAdjunction
public import StacksFrontier.Topology.Sheaves.Cohomology.MayerVietoris.RestrictionCoverShortExact
-- Not a `public import`: this module needs `exactFunctorHomologyIso` and
-- `exactFunctorDerivedHomologyIso` only inside private proofs, and re-exporting
-- `ClosedSubsetPushforward` would make `AlgebraicGeometry.CohomologySupportedOn` visible
-- alongside this module's own `CohomologySupportedOn` in every importer.
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Pushforward and restriction for complexes with closed support

Let `U` be an open subspace of a ringed space and let `T` be a closed subset contained in
`U`. An object of the derived category whose cohomology sheaves are supported on `T` is
canonically isomorphic to the derived pushforward of its restriction to `U`. Likewise,
extension by zero and derived pushforward agree on objects over `U` whose cohomology is
supported on `T`.

## Main definitions

* `CohomologySupportedOn` says that every cohomology sheaf of a derived object has vanishing
  stalks away from a specified subset.
* `derivedPushforwardRestrictionUnit` is the canonical map from an object to the derived
  pushforward of its restriction.
* `extensionByZeroToDerivedPushforward` is the canonical comparison from extension by zero to
  derived pushforward.
* `derivedOpenPushforward` is the derived pushforward `Rj_*` along the open subspace, the total
  right derived functor of `j_*`, with comparison map `derivedOpenPushforwardUnit`.

## Main results

* `isIso_derivedOpenPushforward_restrictionUnit_app_of_supported` is part (1) of Tag 08DF:
  `E ⟶ Rj_*(E|_U)` is an isomorphism for `E` supported on `T`.
* `isIso_extensionByZeroToDerivedOpenPushforward_app_of_supported` is part (2) of Tag 08DF:
  `j_! F ⟶ Rj_* F` is an isomorphism for `F` supported on `T`.
* `isIso_derivedPushforwardRestriction_unit_of_supported` and
  `isIso_extensionByZeroToDerivedPushforward_app_of_supported` are the same two assertions for
  an arbitrary right derived functor of `j_*`.
* `isZero_Q_restrictPush_of_supported` is the vanishing of `j_*(K|_A)` on an open `A` disjoint
  from the support, at a K-injective representative of `K`.
* `isIso_derived_of_isIso_restrictions_on_cover_of_exact_jStar`: a morphism of the derived category
  whose restrictions to two opens covering the space are invertible is invertible.

## Implementation notes

Additivity and exactness of `j^*`, `j_!` and `j_*` are **not** hypotheses of anything below.
They are unconditional global instances, proved once in
`StacksFrontier/Topology/Sheaves/OpenImmersion/ModuleExtensionByZeroExact.lean` —
`ExtensionByZeroModules.jStar_additive`, `jStar_preservesFiniteLimits`,
`jStar_preservesFiniteColimits`, `jShriek_additive`, `jShriek_preservesFiniteLimits`,
`jShriek_preservesColimitsOfSize` and `jPush_additive` — and are synthesized at each use here.
`j_*` is additive and left exact only, and nothing below asks more of it than additivity.

The two derived categories are **instance arguments**: every statement below takes
`[HasDerivedCategory (SheafOfModules O)]` and, where the open subspace appears,
`[HasDerivedCategory (SheafOfModules (resRing U O))]`, rather than fixing a model with a
file-level `attribute [local instance] HasDerivedCategory.standard`. Nothing in the argument
needs the standard model, and no input to it mentions one. Keeping
the model free is what makes these results usable at the locally small model of
`StacksFrontier/Homology/DerivedCategory/LocallySmall.lean`, which is the only model at which the
compact-generation statements of [Stacks, Tag 09IS] and [Stacks, Tag 0A9A] have content; a
statement proved for the standard model says nothing about that one. The derived category of the
complement `X \ T` is a different matter — it occurs only inside the proof of part (2), as the
second half of a cover on which an isomorphism is detected, so there the standard model is
chosen locally and no binder is spent on it.

A ringed space is presented by a topological space and a sheaf of possibly noncommutative
rings; this harmlessly generalizes the source. Support is stated stalkwise, in the module-sheaf
category used by the derived functors. The two main results state parts (1) and (2),
respectively. Their natural transformations are constructed using the fully faithful
precomposition functor associated to localization. For part (1), the transformation on
the homotopy category is the unit of `j^* ⊣ j_*` followed by the right-derived comparison;
for part (2), it is the canonical `j_! ⟶ j_*` transformation of the underived adjoint
triple followed by that comparison. Thus neither map depends on an independently chosen
derived adjunction, and both are natural in the derived object.

The route to part (1) is the one the Stacks text takes, by way of the cover `X = U ∪ (X \ T)`.
Concretely the input is the *sheaf-level* Mayer--Vietoris short exact sequence of Tag 08BV,
`Stacks.Cohomology.RestrictionCover.restrictionCoverShortExact`, applied to a K-injective
resolution with injective terms; it is turned into a distinguished triangle by
`DerivedCategory.triangleOfSES`. The functorial unbounded Mayer--Vietoris triangle in the
derived category is *not* used: the triangle is needed only at a K-injective representative,
where the short exact sequence of complexes already provides it, and the two terms that must
vanish do so because an acyclic K-injective complex is null-homotopic and additive functors
preserve null-homotopy. See `isZero_Q_restrictPush_of_supported`.

## References

* [The Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
* [The Stacks Project, Tag 08BV](https://stacks.math.columbia.edu/tag/08BV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TopologicalSpace
open CategoryTheory.Pretriangulated
open AlgebraicGeometry
open ZeroObject
open ExtensionByZeroModules
open Stacks.Cohomology.RestrictionCover

universe u

namespace Stacks.Cohomology.PushforwardRestriction

open Stacks.Cohomology.SupportedComplexes (exactFunctorHomologyIso exactFunctorDerivedHomologyIso)

-- NO `exactFunctorHomologyIso` / `exactFunctorDerivedHomologyIso` HERE. The two private
-- definitions that stood here were byte-identical to
-- `Stacks.Cohomology.SupportedComplexes.exactFunctorHomologyIso` and
-- `...exactFunctorDerivedHomologyIso`
-- (`StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/ClosedSubsetPushforward.lean`
-- :115, :130), which this module now imports and whose names the uses below resolve to.

/-- An object of a derived category is zero if all of its cohomology objects are zero. -/
lemma isZero_derived_of_homology_isZero
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (E : DerivedCategory C)
    (hE : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor C n).obj E)) :
    IsZero E := by
  have hzero : IsIso (0 : E ⟶ E) := by
    rw [DerivedCategory.isIso_iff]
    intro n
    exact (hE n).isIso (hE n) _
  exact (IsZero.iff_id_eq_zero E).2 (isIsoZeroSelfEquiv E hzero)

/-! ### The vanishing terms of the Mayer--Vietoris sequence

On an open `A` disjoint from the support, the restriction of a K-injective representative is
null-homotopic, and `jPush A O` is additive, so `restrictPush O A` applied to that
representative is null-homotopic too, hence zero in the derived category. This is the step
that replaces any appeal to a derived base-change formula. -/

/-! ### The biproduct projections of the middle term -/

/-! ### The restriction unit is invertible on a supported K-injective representative -/

/-! ### K-injective resolutions -/

/-! ### The comparison maps -/

/-! ### The derived pushforward along the open subspace -/

end Stacks.Cohomology.PushforwardRestriction

end
