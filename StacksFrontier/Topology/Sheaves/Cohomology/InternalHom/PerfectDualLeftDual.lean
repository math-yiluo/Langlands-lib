module

public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.CompositionApplicationLawGeneral
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedApplicationRightUnitLaw
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedDualEvaluationAsApplication
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.RingedSitePerfectnessFromTheSpace
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.PerfectnessFromTheRingedSite
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFiniteFreeSummand.TensorDualEndomorphism
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.InvertibleObjects
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.PerfectDual
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The derived dual of a perfect object is a left dual

Let `(X, O_X)` be a ringed space and let `K` be a perfect object of `D(O_X)`, with
`K^∨ = RSheafHom(K, O_X)`.  The canonical map `K ⊗^L_{O_X} K^∨ ⟶ RSheafHom(K, K)` is an
isomorphism; let `η : O_X ⟶ K ⊗^L_{O_X} K^∨` be the map sending `1` to the section corresponding
to `id_K` under it, and `ε : K^∨ ⊗^L_{O_X} K ⟶ O_X` the evaluation map.  Then `K^∨, η, ε` is a
left dual of `K` (Stacks 0FPC): the two triangle identities

`(1 ⊗ ε) ∘ (η ⊗ 1) = id_K` and `(ε ⊗ 1) ∘ (1 ⊗ η) = id_{K^∨}`

hold.  The first is the composite of the defining property of `η`, the unit law of the
application morphism, and the composition law
`Stacks.SheafOfModules.compositionApplicationLaw` at intermediate object `O_X`; the second
follows from the first because `ε` detects endomorphisms of `K^∨`.

## Main results

* `Stacks.SheafOfModules.exactPairingDerivedDual`: the exact pairing `(K, K^∨)` with
  coevaluation `η` and evaluation `ε`.
* `Stacks.SheafOfModules.derivedDual_isLeftDual`: Stacks 0FPC.

## References

* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace Stacks.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] Stacks.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  Stacks.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  Stacks.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- **The composition law at intermediate object the structure sheaf**, in the monoidal spelling
of Stacks 0FPT and with the inner application written as the evaluation `ε` of `K^∨`. -/
theorem derivedSheafHomComposition_structureSheaf_whiskerRight_comp_derivedSheafHomCounit
    (K : DerivedCategory (StructureSheafModules Rc)) :
    (letI := derivedMonoidalStructure Rc
    derivedSheafHomComposition Rc K
          (RingedSite.derivedStructureSheaf (ringedSite Rc)) K ▷ K ≫
        derivedSheafHomCounit Rc K K =
      (α_ (((derivedSheafHom Rc).obj
            (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).obj K)
          (derivedDual Rc K) K).hom ≫
        (((derivedSheafHom Rc).obj
            (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).obj K ◁
          derivedDualEvaluation Rc K) ≫
          derivedSheafHomCounit Rc
            (RingedSite.derivedStructureSheaf (ringedSite Rc)) K) := by
  have h := compositionApplicationLaw Rc K (RingedSite.derivedStructureSheaf (ringedSite Rc)) K
  unfold CompositionApplicationLaw at h
  rw [derivedSheafHomCounit_structureSheaf_eq_derivedDualEvaluation] at h
  exact h

variable (K : DerivedCategory (StructureSheafModules Rc))

/-- **The left dual of a perfect object.**  For a perfect `K` the coevaluation
`η = Stacks.SheafOfModules.derivedDualCoevaluation` and the evaluation
`ε = Stacks.SheafOfModules.derivedDualEvaluation` form an exact pairing of `K` with
`K^∨ = RSheafHom(K, O_X)`. -/
@[instance_reducible]
def exactPairingDerivedDual (hK : (ringedSite Rc).IsPerfect K) :
    (letI := derivedMonoidalStructure Rc
    ExactPairing K (derivedDual Rc K)) :=
  exactPairingDerivedDualOfCompositionLaw Rc K hK
    (derivedSheafHomComposition_structureSheaf_whiskerRight_comp_derivedSheafHomCounit Rc K)

section RingedSpace

variable (X : RingedSpace.{u, u}) (K : DerivedCategory (StructureSheafModules X.sheaf))

end RingedSpace

end Stacks.SheafOfModules

end
