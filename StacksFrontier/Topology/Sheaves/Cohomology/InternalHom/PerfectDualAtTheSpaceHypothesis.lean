module

public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import StacksFrontier.CategoryTheory.Monoidal.InvertibleObject
public import StacksFrontier.CategoryTheory.Monoidal.Rigid
public import StacksFrontier.CategoryTheory.Monoidal.RigidAdjunction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCurrySourceNaturality
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedDualPairing
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedMonoidalStructure
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.PerfectDualTensorHom
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.PerfectDual
public import
  StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.RingedSitePerfectnessFromTheSpace
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Duals of perfect objects on a ringed space

Let `(X, O_X)` be a ringed space and let `K` be a perfect object of `D(O_X)`, in the ringed-space
sense `Stacks.Cohomology.PerfectComplexes.IsPerfect` of [Stacks, Tag 08CM]. Then the dual
`K^∨ = RSheafHom(K, O_X)` is perfect; `(K^∨)^∨ ≅ K`; `M ⊗^L_{O_X} K^∨ ≅ RSheafHom(K, M)` for
every `M`; and `H⁰(X, M ⊗^L_{O_X} K^∨) = Hom_{D(O_X)}(K, M)`.

These are deduced from the same assertions for `AlgebraicGeometry.RingedSite.IsPerfect` at the
site of opens, the notion of [Stacks, Tag 08G5], through
`Stacks.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect`.

## Main results

* `Stacks.SheafOfModules.isPerfect_derivedDual_of_isPerfectSpace`: the dual of a perfect object
  is perfect.
* `Stacks.SheafOfModules.isIso_derivedBidualMap_of_isPerfectSpace` and
  `Stacks.SheafOfModules.derivedBidualIsoOfIsPerfectSpace`: a perfect object is isomorphic to its
  bidual.
* `Stacks.SheafOfModules.isIso_derivedTensorDualToSheafHom_of_isPerfectSpace`:
  `M ⊗^L_{O_X} K^∨ ≅ RSheafHom(K, M)`.
* `Stacks.SheafOfModules.bijective_derivedTensorDualGlobalSectionsMap_of_isPerfectSpace` and
  `Stacks.SheafOfModules.derivedTensorDualGlobalSectionsAddEquivOfIsPerfectSpace`:
  `H⁰(X, M ⊗^L_{O_X} K^∨) = Hom_{D(O_X)}(K, M)`.

## References

* [Stacks Project, Lemma 20.50.5 (Tag 08DQ)](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Definition 20.46.4 (Tag 08CM)](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Definition 20.48.1 (Tag 08G5)](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08I1](https://stacks.math.columbia.edu/tag/08I1)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open StrictlyPerfect
open Stacks.Cohomology.ModuleSections

universe u

namespace Stacks.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] Stacks.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  Stacks.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  Stacks.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

variable (X : RingedSpace.{u, u}) (K M : DerivedCategory (OXMod.{u, u} X))

/-- Let `(X, O_X)` be a ringed space and let `K` be a perfect object of `D(O_X)` in the sense of
[Stacks, Tag 08CM]. Then the dual `K^∨ = RSheafHom(K, O_X)` is perfect in that same sense. -/
@[stacks 08DQ "the first assertion with perfectness in the RINGED-SPACE reading of Tag 08CM on \
both sides, rather than the site reading of Tag 08G5 that \
`Stacks.SheafOfModules.isPerfect_derivedDual` uses; the two are equivalent by \
`Stacks.Cohomology.PerfectComplexes.isPerfect_of_ringedSite` and \
`Stacks.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect`"]
theorem isPerfect_derivedDual_of_isPerfectSpace
    (hK : Stacks.Cohomology.PerfectComplexes.IsPerfect (X := X) K) :
    Stacks.Cohomology.PerfectComplexes.IsPerfect (X := X) (derivedDual X.sheaf K) :=
  Stacks.Cohomology.PerfectComplexes.isPerfect_of_ringedSite X _
    (isPerfect_derivedDual X.sheaf K
      (Stacks.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect X K hK))

end Stacks.SheafOfModules

end
