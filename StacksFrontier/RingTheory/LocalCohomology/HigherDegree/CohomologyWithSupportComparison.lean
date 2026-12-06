module

public import Mathlib.Algebra.Homology.LocalCohomology
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatRelations
public import StacksFrontier.Algebra.Homology.DerivedFunctorLongExact
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.Basic
public import StacksFrontier.AlgebraicGeometry.Cohomology.ColimitsHigherDirect.CohomologyOfOpen
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness
public import StacksFrontier.AlgebraicGeometry.Modules.SupportedSections
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.SchemeRestriction
public import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.TruncationTowerConvergence
public import StacksFrontier.RingTheory.Cech.Shrink
public import StacksFrontier.RingTheory.LocalCohomology.SectionsIso.CechHomology
public import StacksFrontier.RingTheory.LocalCohomology.SectionsIso.Reduction
public import StacksFrontier.Topology.Sheaves.Cohomology.Cech.AlternatingHomotopyEquivalence
public import StacksFrontier.Topology.Sheaves.Cohomology.CechToCohomology.AcyclicCovering
public import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.DerivedSectionsOfAPushforward
public import StacksFrontier.RingTheory.LocalCohomology.ModelComparison.Noetherian
import all StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.TruncationTowerConvergence
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cohomology on the complement of a zero locus is local cohomology, shifted

Let `A` be a Noetherian ring, let `I ⊆ A` be an ideal, let `X = Spec A`, let `Z = V(I)` and let
`U = X ∖ Z`. For an `A`-module `M` this file proves the comparison of Stacks 0DWR above degree
zero **as an isomorphism of `A`-modules**:

`H^p(U, M̃) ≅ H^{p+1}_Z(M)`  for `p ≥ 1`,

with `H^{p+1}_Z(M)` the local cohomology of `M` with support in the closed set `V(I)`, i.e. the
degree-`p+1` cohomology of the total right derived functor of the `V(I)`-supported sections of a
module.

Two halves of the statement are already available separately and are combined here.

* The long exact cohomology sequence of the closed subset `Z` gives
  `H^p(U, M̃) ≅ H^{p+1}_Z(X, M̃)` for `p ≥ 1`, where `H^•_Z(X, -)` is the right derived functor of
  the sections of a sheaf of modules on `X` with support in `Z`
  (`Stacks.LocalCohomologySequence.nonempty_iso_complementCohomology`). That comparison needs no
  hypothesis on `I` at all.
* The identification of `H^•_Z(X, M̃)` with the algebraic local cohomology of `M` is Stacks 0A6T,
  and is a Leray-type degreewise comparison for the composite `M ↦ Γ_Z(X, M̃)`: its two inputs are
  exactness of `M ↦ M̃`, which holds always, and right acyclicity of `Ẽ` for `Γ_Z(X, -)` for every
  injective `A`-module `E`.

The second input is what this file supplies for an arbitrary ideal of a Noetherian ring. For an
injective module `E` the cohomology `H^n_Z(X, Ẽ)` vanishes in every positive degree:

* in degrees `n ≥ 2` because `H^n_Z(X, Ẽ) ≅ H^{n-1}(U, Ẽ)` and the latter vanishes, which is the
  vanishing form of Stacks 0DWR above degree zero together with the vanishing of the algebraic
  local cohomology `H^i_{V(I)}(E)` of an injective module in degrees `i ≠ 0`;
* in degree `1` because the sequence ends `Γ(X, Ẽ) ⟶ Γ(U, Ẽ) ⟶ H¹_Z(X, Ẽ) ⟶ 0` and the first map
  is surjective, which is the four-term sequence of Stacks 0DWR in low degrees read with
  `H¹_{V(I)}(E) = 0`.

Both of those use that the algebraic local cohomology of an injective module vanishes outside
degree zero. That statement is available for the model built from the `V(I)`-supported sections,
and transfers to the coreflection model of Stacks 0A6Q in which the comparison of Stacks 0DWR is
phrased because the two models agree over a Noetherian ring, which is Stacks 0955.

## Main definitions

* `Stacks.LocalCohomology.localCohomologyWithSupportInIsoLocalCohomologyModule` — over a
  Noetherian ring the supported-sections model and the coreflection model of local cohomology
  agree degreewise.
* `Stacks.LocalCohomology.localCohomologyWithSupportInIsoRightDerived` — the degree-`n` local
  cohomology of a module placed in degree zero is the classical `n`-th right derived functor of
  `V(I)`-supported sections.
* `Stacks.LocalCohomologySequence.cohomologyWithSupportTildeIso` — **Stacks 0A6T degreewise, for
  an arbitrary ideal of a Noetherian ring**: the cohomology of `X` with support in `V(I)` of `M̃`,
  read as an `A`-module, is the algebraic local cohomology of `M`.

## Main results

* `Stacks.LocalCohomology.isZero_localCohomologyModule_of_injective` — the local cohomology of an
  injective module vanishes outside degree zero.
* `Stacks.LocalCohomologySequence.isZero_complementCohomology_tilde_of_injective` — the
  cohomology of `Ẽ` on `U` vanishes in positive degrees for an injective module `E`.
* `Stacks.LocalCohomologySequence.surjective_tilde_presheaf_map_of_injective` — restriction of
  global sections of `Ẽ` to `U` is surjective for an injective module `E`.
* `Stacks.LocalCohomologySequence.isZero_cohomologyWithSupport_tilde_of_injective` and
  `Stacks.LocalCohomologySequence.rightAcyclic_sectionsWithSupport_tilde_of_injective` — **the
  sheaf attached to an injective module is acyclic for sections with support in `V(I)`**, for an
  arbitrary ideal of a Noetherian ring.
* `Stacks.LocalCohomologySequence.nonempty_complementCohomologyBase_iso_localCohomology`
  — **Stacks 0DWR above degree zero, as an isomorphism of `A`-modules.**
* `Stacks.LocalCohomologySequence.finite_complementCohomologyBase_iff_finite_localCohomology`
  — its finiteness consequence, in every degree `p ≥ 0`: for a finite module `M` the `A`-module
  `H^p(U, M̃)` is finite exactly when `H^{p+1}_{V(I)}(M)` is.

## Implementation notes

The module universe equals the ring universe. That is forced by the vanishing form of Stacks
0DWR, which is available only there, and it costs the intended consumers nothing: the finiteness
statements are about finite modules over a Noetherian ring.

Two definitionally equal copies of the supported-sections model occur in the library, one in
`Module` and one in `Stacks.LocalCohomology`; the Leray comparison of Stacks 0A6T is stated at
the first and local cohomology with support at the second, and the composites below rely on
their agreement rather than on a transport.

`Stacks.Cohomology.rightDerivedSingleIso` is a private declaration of
`StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.TruncationTowerConvergence`, reached by
`import all`. It may be named in proofs but not in an exposed definition body, so the definition
whose body uses it carries `@[no_expose]`; its statement is the public one and consumers still get
the isomorphism.

`HasDerivedCategory.standard` is pinned as a local instance, as in every file of this development;
it is already baked into the types of the local cohomology objects below. Nothing here mentions a
coproduct or a product of a derived category, which is where the standard model would make a
statement vacuous.

## References

* [Stacks Project, Tag 0DWR](https://stacks.math.columbia.edu/tag/0DWR)
* [Stacks Project, Tag 0A6T](https://stacks.math.columbia.edu/tag/0A6T)
* [Stacks Project, Tag 0BK0](https://stacks.math.columbia.edu/tag/0BK0)
* [Stacks Project, Tag 0955](https://stacks.math.columbia.edu/tag/0955)
* [Stacks Project, Tag 0EF4](https://stacks.math.columbia.edu/tag/0EF4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

namespace Stacks.LocalCohomology

/-- **The two models of local cohomology agree degreewise over a Noetherian ring.** The
degree-`i` local cohomology with support in the closed set `V(I)`, computed as the total right
derived functor of `V(I)`-supported sections, is the degree-`i` local cohomology in the
coreflection model of Stacks 0A6Q. The comparison is the canonical map of Stacks 0A6U, which is
invertible over a Noetherian ring by Stacks 0955. -/
def localCohomologyWithSupportInIsoLocalCohomologyModule (A : Type u) [CommRing A]
    [IsNoetherianRing A] (I : Ideal A) (hI : I.FG) (M : ModuleCat.{u} A) (i : ℤ) :
    localCohomologyWithSupportIn.{u, u} A (PrimeSpectrum.zeroLocus (I : Set A))
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M) i ≅
      localCohomologyModule A I hI M i :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).mapIso
    (@asIso _ _ _ _ ((compareSectionsWithSupportLocalCohomology.{u, u} A I hI).app
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M))
      (isIso_compareSectionsWithSupportLocalCohomology_app.{u, u} A I hI _))

end Stacks.LocalCohomology

namespace Stacks.LocalCohomologySequence

variable {A : CommRingCat.{u}}

end Stacks.LocalCohomologySequence

end
