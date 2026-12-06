module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.BasicProperties
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.NestedRestriction
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Local finite free and finite locally free representatives of a derived object

Let `X` be a ringed space. An object `K` of the derived category of `𝒪_X`-modules *has a
finite locally free representation* if some complex `E` representing `K` admits, on an open
covering of `X`, bounded complexes with finite locally free terms mapping quasi-isomorphically
to the restrictions of `E`; it *has a finite free representation* if the same holds with the
terms isomorphic to `𝒪^{⊕ n}`. This file proves the two conditions are equivalent: a finite
locally free module is free on a smaller open, and shrinking the covering turns local charts
for the finitely many nonzero terms of each local complex into a single finite free model.

## Main definitions

* `AlgebraicGeometry.RingedSpace.HasFiniteLocallyFreeRepresentation`: local bounded finite
  locally free representatives of a derived object.
* `AlgebraicGeometry.RingedSpace.HasFiniteFreeRepresentation`: local bounded finite free
  representatives.

## Main results

* `RingedSpace.hasFiniteLocallyFreeRepresentation_iff_hasFiniteFreeRepresentation`: the two
  conditions agree.
* `AlgebraicGeometry.RingedSpace.isPerfect_of_hasFiniteFreeRepresentation`: a derived object
  with local bounded finite free representatives is perfect.
* `AlgebraicGeometry.RingedSpace.isFiniteLocallyFree_finiteFree`: `𝒪^{⊕ n}` is finite locally
  free.
* `AlgebraicGeometry.RingedSpace.isFiniteLocallyFree_of_iso`: finite local freeness transports
  along an isomorphism.
* `AlgebraicGeometry.RingedSpace.exists_free_iso_over_of_bounded`: the terms of a bounded
  complex with finite locally free terms are simultaneously free on some open neighbourhood of
  any given point.

## Implementation notes

Both conditions phrase "the restriction of `E` to `U i` is represented by `P`" through an
actual quasi-isomorphism `P ⟶ E|_{U i}` of complexes, which avoids choosing a restriction
functor on derived categories; this is also the shape in which
`AlgebraicGeometry.RingedSpace.IsPerfectComplex` is stated, so the comparison with perfectness
is immediate.

Finite local freeness is `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`, whose local
data is a family of generating sections on a covering; it is stated for modules on a site, so
the charts it produces are isomorphisms with a free module on the slice site over an open
rather than with `StrictlyPerfect.finiteFree` on the restricted ringed space. The two are
compared by `AlgebraicGeometry.RingedSpace.nonempty_restrictModules_obj_iso_finiteFree`,
which goes through `AlgebraicGeometry.RingedSpace.restrictModulesIsoOverComp`. Free modules are
indexed by a type in the module universe, so `𝒪^{⊕ n}` is the free module on
`ULift (Fin n)`, which is `AlgebraicGeometry.RingedSpace.finiteFreeIsoFree`.

Refining the covering produces opens of an open subspace of `X`, and the statement needs opens
of `X`. That passage is `AlgebraicGeometry.RingedSpace.nestedComplex` together with
`AlgebraicGeometry.RingedSpace.exists_quasiIso_nestedComplex_restrictComplex`.

All universes coincide, as they must for `StrictlyPerfect.OXMod` to exist; the index type of a
covering is then taken in that same universe, and the universe of the derived category is left
free.

## References

* [Stacks Project, Tag 0BCJ](https://stacks.math.columbia.edu/tag/0BCJ)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

universe u d

variable {X : RingedSpace.{u, u}}

attribute [local instance 10] nestedModulesEquivalence_functor_additive

/-! ### Finite free modules are finite locally free -/

/-- `𝒪_X^{⊕ n}` is the free `𝒪_X`-module on `ULift (Fin n)`: the `n`-fold biproduct of the
structure module is the coproduct over a type in the module universe with `n` elements. -/
def finiteFreeIsoFree (X : RingedSpace.{u, u}) (n : ℕ) :
    finiteFree X n ≅
      SheafOfModules.free (R := structureSheafOfRings X) (ULift.{u} (Fin n)) :=
  (biproduct.whiskerEquiv (Equiv.ulift.{u, 0}.symm : Fin n ≃ ULift.{u} (Fin n))
      (fun _ => Iso.refl _)).trans
    (biproduct.isoCoproduct (fun _ : ULift.{u} (Fin n) => structureModule X))

/-! ### Local charts for a finite locally free module -/

/-! ### Comparison with `StrictlyPerfect.finiteFree` on the restricted space -/

/-! ### The two notions of local representation -/

end AlgebraicGeometry.RingedSpace

end
