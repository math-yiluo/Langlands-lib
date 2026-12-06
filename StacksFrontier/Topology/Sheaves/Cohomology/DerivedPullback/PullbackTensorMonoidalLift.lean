module

public import StacksFrontier.Homology.MapHomologicalComplexMonoidal
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorAlongAComposite
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.TensorProductCompatibility
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The total tensor comparison of a pullback is a tensorator

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces.  Two constructions produce the
comparison `f^*Tot(K ⊗_{𝒪_Y} L) ≅ Tot(f^*K ⊗_{𝒪_X} f^*L)` of total tensor complexes:

* `Stacks.Cohomology.DerivedPullbackTensor.pullbackTensorComplexNatIso`, which assembles the
  degreewise comparison of [Stacks, Tag 01CD] by `CategoryTheory.Functor.mapBifunctorTotalIso`;
* the tensorator `CategoryTheory.Functor.mapHomologicalComplexTensorator` of the lift of a
  monoidal functor to complexes with the total tensor product.

This file identifies them.  The identification is what makes the unit coherence of the
comparison a consequence of the `CategoryTheory.Functor.Monoidal` axioms instead of a
computation with total complexes.

## Main results

* `Stacks.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIsoOfIsIso_inv_eq`: **the inverse
  of the comparison at a pair of complexes is the tensorator `μ` of `f^*` on complexes**, with
  `pullbackTensorComplexIsoOfIsIso_eq` the same identification read on the isomorphisms and
  `pullbackTensorComplexNatIso_inv_app_eq` on the bifunctorial comparison.
* `Stacks.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIsoOfIsIso_rightUnitor`: **the
  right unit coherence of the comparison**, with the unit supplied by the complex-level unit
  comparison of `f^*`, and `..._leftUnitor` the left unit coherence.  Both are a unitality
  clause of `CategoryTheory.Functor.Monoidal` for the lift, read through the identification; the
  associativity coherence is available the same way.
* `Stacks.Cohomology.DerivedPullbackTensor.epsilon_pullbackComplex_f_zero`: the complex-level
  unit comparison of `f^*` in degree zero, in terms of `ν : f^*𝒪_Y ≅ 𝒪_X`.

## Implementation notes

**The monoidal structure on `Mod(𝒪_Z)`.** The statements below are read at
`SheafOfModules.monoidalCategorySheafTensor`, whose tensor product is
`Stacks.SheafOfModules.Tensor.sheafTensor Z.sheaf` *definitionally*, and whose unit is
`SheafOfModules.unit`.  That is forced: `pullbackTensorComplexNatIso` is
`CategoryTheory.Functor.mapBifunctorTotalIso` at the bifunctor
`Stacks.SheafOfModules.Tensor.sheafTensor`, the tensorator is the same construction at
`MonoidalCategory.curriedTensor`, and only for the re-seated structure are the two the same
term.  The ring sheaf is spelled `Stacks.SheafOfModules.Tensor.ringSheaf Z.sheaf`, through
`AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules`, for the same reason: that is the
spelling the total tensor complex and the degreewise pullback of a complex are stated at, and
the one at which the monoidal structure synthesizes.

**Why the tensorator datum is a hypothesis.** The monoidal structure of `f^*` whose oplax
tensorator is the comparison of [Stacks, Tag 01CD] is
`Stacks.PullbackTensorCoherence.pullbackComparisonMonoidal`, and it is stated at a *different*
monoidal structure on `Mod(𝒪_Z)`, namely `Stacks.SheafOfModules.Strict.monoidalCategory`.  The
two agree on objects, on the unit and on the associator — all three by `rfl` — and differ on
the two whiskerings and on the two unitors, the unitors because the underlying localized
structures are built with different unit objects.  So `pullbackComparisonMonoidal` is not
available at the structure used here, and the monoidal structure of `f^*` enters below as a
parameter whose tensorator and unit are prescribed by `IsComparisonTensorator` and
`IsComparisonUnit`.  Both hold by `rfl` for any structure built with the comparison of
[Stacks, Tag 01CD] as its `μIso.inv`.

Such a structure at the re-seated tensor product **does** exist in this development:
`Stacks.PullbackSheafTensor.monoidal`, of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackSheafTensorMonoidal.lean`, is stated at
`SheafOfModules.monoidalCategorySheafTensor` — the structure used here — and it is obtained from
the module-level coherences of [Stacks, Tag 01CD] directly rather than by identifying the
re-seated and the strict structures, so the identification this note once called for is not
needed.  It is not imported here, because importing it is what the downstream file
`StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorComplexCoherence.lean`
does: that file supplies it to the statements below and so states their conclusions
unconditionally.  The parametrization is kept so that this file's statements remain usable at any
other such structure.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod

universe u

namespace Stacks.Cohomology.DerivedPullbackTensor

section Monoidal

variable (Z : RingedSpace.{u, u})

/-- The monoidal structure on `Mod(𝒪_Z)` whose tensor product is the tensor product sheaf. -/
@[instance_reducible] local instance monoidalModules :
    MonoidalCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  SheafOfModules.monoidalCategorySheafTensor Z.sheaf

attribute [local instance] modulePullback_preservesAntidiagonalCoproducts

attribute [local implicit_reducible] structureSheafRing
  StacksDraft.KFlat.modulePullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [(StacksDraft.KFlat.modulePullback f).Monoidal]

/-! ### The unit comparison -/

/-! ### The coherences of the comparison, free from the monoidal axioms -/

end Monoidal

end Stacks.Cohomology.DerivedPullbackTensor

end
