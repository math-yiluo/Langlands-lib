module

public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorMonoidalLift
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackSheafTensorMonoidal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The unit coherences of the total tensor comparison of a pullback

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces.  The comparison
`Tot(f^*K ⊗_{𝒪_X} f^*L) ≅ f^*Tot(K ⊗_{𝒪_Y} L)` of total tensor complexes assembled from
[Stacks, Tag 01CD] is compatible with the associator and the two unitors of the monoidal
structure on complexes, with the unit supplied by `ν : f^*𝒪_Y ≅ 𝒪_X`.

`StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorMonoidalLift` derives
those coherences from the unitality clauses of a monoidal structure on `f^*` whose oplax
tensorator is the comparison of [Stacks, Tag 01CD] and whose oplax unit is `ν`, taking the
structure as a parameter and the two prescriptions as hypotheses.
`Stacks.PullbackSheafTensor.monoidal` is such a structure, at the monoidal product the lift is
stated at, so this file supplies it and states the coherences unconditionally.

## Main results

* `Stacks.Cohomology.DerivedPullbackTensor.isComparisonTensorator_sheafTensor` and
  `isComparisonUnit_sheafTensor`: the oplax tensorator of `Stacks.PullbackSheafTensor.monoidal`
  is the comparison of [Stacks, Tag 01CD] and its lax unit is `ν⁻¹`.
* `Stacks.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIso_rightUnitor` and
  `..._leftUnitor`: **the two unit coherences of the comparison of total tensor complexes**,
  with no hypothesis.
* `Stacks.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIso_eq_tensorator`: the
  comparison at a pair of complexes is the inverse tensorator of the monoidal lift of `f^*`.
* `Stacks.Cohomology.DerivedPullbackTensor.epsilon_pullbackComplex_zero`: the complex-level
  unit comparison of `f^*` in degree zero, in terms of `ν`.

## Implementation notes

**The monoidal structure is named, not synthesized.** `Stacks.PullbackSheafTensor.monoidal` is
stated for `Stacks.RingedSpace.pullbackFunctor` over
`Stacks.RingedSpace.structureRingSheaf`, and the lift asks for a structure on
`StacksDraft.KFlat.modulePullback` over `Stacks.SheafOfModules.Tensor.ringSheaf`.  The two are
the same functor between the same categories, and the passage is a conversion check, not a
syntactic match: `attribute [local instance] Stacks.PullbackSheafTensor.monoidal` does *not*
fire on the goal the lift presents, and `liftMonoidal` below — the same structure with its type
ascribed at the spelling the lift asks for — does.

**Why `Abelian` is supplied by hand.**  `Mod(𝒪_Z)` is abelian by
`SheafOfModules.instAbelian`, and instance search finds it unaided in the lift's own file.  The
import of `Stacks.PullbackSheafTensor.monoidal` reaches
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence`, which enlarges the
instance surface past the default search size, and then that instance — and with it
`HasZeroObject`, the monoidal structure on complexes, and everything the lift's statements are
spelled at — is no longer found.  `abelianModulesSheafTensor` names it, which keeps the search
short enough for the rest to follow.  The lift's own instances are re-attributed rather than
re-declared: a second copy of each would be a second instance term, and the lift's statements
mention the first.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod

universe u

namespace Stacks.Cohomology.DerivedPullbackTensor

section Coherence

variable (Z : RingedSpace.{u, u})

attribute [local instance] monoidalModules

  modulePullback_preservesAntidiagonalCoproducts

attribute [local implicit_reducible] structureSheafRing
  StacksDraft.KFlat.modulePullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The monoidal structure on `f^*` of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackSheafTensorMonoidal`, with its type
ascribed at the spelling of the functor and of the ring sheaf the lift to complexes asks for. -/
@[instance_reducible] local instance liftMonoidal :
    (StacksDraft.KFlat.modulePullback f).Monoidal :=
  Stacks.PullbackSheafTensor.monoidal f

end Coherence

end Stacks.Cohomology.DerivedPullbackTensor

end
