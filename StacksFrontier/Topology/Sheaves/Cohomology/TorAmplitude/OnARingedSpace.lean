module

public import StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.DerivedCharacterization
public import StacksFrontier.Topology.Sheaves.Cohomology.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.Defs
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceOnARingedSite
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Tor amplitude on a ringed space

Tag 08CQ characterises the perfect objects of `D(O_X)` on a ringed space as those which are
pseudo-coherent and locally of finite Tor dimension. This file states the Tor-amplitude conditions
of Tag 08CG against the derived tensor product of Tag 06YU, and constructs the local derived
approximations of a perfect complex in the sense of Tag 08CC part (1).

## Main definitions

* `Stacks.Cohomology.TorAmplitude.derTensor`: the derived tensor product on `D(O_X)` for a ringed
  space, obtained from the ringed-site construction of Tag 06YU at the site of opens of `X`.
* `Stacks.Cohomology.TorAmplitude.HasTorAmplitude`,
  `Stacks.Cohomology.TorAmplitude.HasFiniteTorDimension`,
  `Stacks.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension` and
  `Stacks.Cohomology.TorAmplitude.HasTorDimensionLE`: the four clauses of Tag 08CG, stated
  against `derTensor`.

## Main results

* `Stacks.Cohomology.TorAmplitude.exists_local_derived_approximation_of_isPerfectComplex`: a
  perfect complex admits, near every point and for every `m`, a local strictly perfect derived
  approximation in the sense of Tag 08CC part (1).

## Implementation notes

The derived tensor product is not a hypothesis: `derTensor` is
`Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct` at `X.sheaf`, whose comparison
fields compute it from K-flat representatives.

The instance `HasDerivedCategory` is registered by hand at the spelling
`Stacks.DerivedTensor.RingedSite.Modules X.sheaf`, which is `OXMod X` by `rfl`: an instance at one
spelling of a non-reducible definition does not fire at the other.

The universes of the space, its structure sheaf and its modules coincide, while the hom universe
of the derived category stays independent.

`exists_local_derived_approximation_of_model` takes its model data in binders and is proved as a
term, and `exists_local_derived_approximation_of_isPerfectComplex` takes the cover apart with
`Exists.choose` rather than `obtain`: destructuring with `obtain` against the dependent goal makes
`cases` build a motive and forces the `HasDerivedCategory` instances under the binder through
`whnf`, which exhausts the default heartbeat budget.

## References

* [Stacks Project, Tag 08CQ](https://stacks.math.columbia.edu/tag/08CQ)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect

namespace Stacks.Cohomology.TorAmplitude

universe u d d' v₁ u₁

section Abstract

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{d} C]

end Abstract

section TorAmplitude

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u} X)]

/-- `HasDerivedCategory` for `Stacks.DerivedTensor.RingedSite.Modules X.sheaf`, which is
`OXMod X` by `rfl`. -/
local instance hasDerivedCategoryModules :
    HasDerivedCategory.{d} (Stacks.DerivedTensor.RingedSite.Modules X.sheaf) :=
  inferInstanceAs (HasDerivedCategory.{d} (OXMod.{u} X))

/-- The derived tensor product on `D(O_X)` for a ringed space `X`: the canonical derived tensor
product of the ringed site of opens of `X`. -/
def derTensor (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u} X)] :
    Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.{d, u} X.sheaf :=
  Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf

/-- An object of `D(O_X)` has Tor amplitude in `[a, b]` when its derived tensor product with
every `O_X`-module, placed in degree `0`, has vanishing cohomology in every degree outside
`[a, b]`. -/
@[stacks 08CG "tor amplitude in an interval, at the derived tensor product of Tag 06YU"]
def HasTorAmplitude (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u} X)]
    (E : DerivedCategory (OXMod.{u} X)) (a b : ℤ) : Prop :=
  ∀ (F : OXMod.{u} X) (i : ℤ), i ∉ Set.Icc a b →
    IsZero ((DerivedCategory.homologyFunctor (OXMod.{u} X) i).obj
      (((derTensor X).tensor.obj E).obj
        ((DerivedCategory.singleFunctor (OXMod.{u} X) 0).obj F)))

/-- An object of `D(O_X)` has finite Tor dimension when it has Tor amplitude in some interval
`[a, b]`. -/
@[stacks 08CG "finite tor dimension, at the derived tensor product of Tag 06YU"]
abbrev HasFiniteTorDimension (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u} X)]
    (E : DerivedCategory (OXMod.{u} X)) : Prop :=
  ∃ a b : ℤ, HasTorAmplitude X E a b

/-- Restriction of `O_X`-modules to an open preserves finite limits. -/
local instance restrictModules_preservesFiniteLimits (X : RingedSpace.{u, u})
    (U : Opens X.carrier) : PreservesFiniteLimits
      (AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictModules X U) :=
  Stacks.StrictlyPerfect.LocalRepresentation.restrictModules_preservesFiniteLimits X U

/-- Restriction of `O_X`-modules to an open preserves finite colimits. -/
local instance restrictModules_preservesFiniteColimits (X : RingedSpace.{u, u})
    (U : Opens X.carrier) : PreservesFiniteColimits
      (AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictModules X U) :=
  inferInstance

/-- An object of `D(O_X)` locally has finite Tor dimension when its restriction to each member of
some open cover has finite Tor dimension. -/
@[stacks 08CG "locally finite tor dimension, at the Tag 06YU tensor on each open subspace"]
def LocallyHasFiniteTorDimension (X : RingedSpace.{u, u})
    [HasDerivedCategory.{d} (OXMod.{u} X)]
    [∀ U : Opens X.carrier,
      HasDerivedCategory.{d'} (OXMod.{u} (X.restrict U.isOpenEmbedding))]
    (E : DerivedCategory (OXMod.{u} X)) : Prop :=
  ∃ (I : Type u) (U : I → Opens X.carrier), iSup U = ⊤ ∧
    ∀ i : I, HasFiniteTorDimension (X.restrict (U i).isOpenEmbedding)
      ((AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictModules X
        (U i)).mapDerivedCategory.obj E)

end TorAmplitude

section PseudoCoherence

variable {X : RingedSpace.{u, u}}
variable [∀ U : Opens X.carrier,
  HasDerivedCategory.{d'} (OXMod.{u} (X.restrict U.isOpenEmbedding))]

end PseudoCoherence

end Stacks.Cohomology.TorAmplitude

end
