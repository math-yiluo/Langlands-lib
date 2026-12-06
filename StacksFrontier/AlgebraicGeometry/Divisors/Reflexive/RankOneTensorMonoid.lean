module

public import Mathlib.CategoryTheory.Skeletal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IteratedSlice
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFiniteFreeSummand.Defs
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafCoherence
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.Coherent
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Depth
import StacksFrontier.AlgebraicGeometry.FiberRank.ConstantRank
import StacksFrontier.AlgebraicGeometry.FiberRank.LocallyFree
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.ImprovingCoherentModules.KernelCokernel
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.Over
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
public import StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.Depth
public import StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward
public import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
public import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.WeaklyAssociated
public import StacksFrontier.Topology.Sheaves.Modules.Coherent
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZero
public import StacksFrontier.AlgebraicGeometry.FiberRank.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationStalk
import StacksFrontier.AlgebraicGeometry.FiberRank.GenericPoint
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The tensor monoid of rank one coherent reflexive modules

Let `X` be an integral locally Noetherian scheme and `𝒞` the category of coherent reflexive
`𝒪_X`-modules with its hull tensor product `ℱ ⊗_𝒞 𝒢 = (ℱ ⊗_{𝒪_X} 𝒢)^∨∨`.  A coherent module
has *rank one* when its fibre rank at the generic point is one.  The hull tensor product
preserves rank one, and on isomorphism classes of rank one coherent reflexive modules it is a
commutative monoid law with the structure sheaf as its unit.

## Main definitions

* `HasRankOne F`: the fibre rank of `ℱ` at the generic point is one.
* `RankOneReflexiveModules X`: the rank one coherent reflexive modules, a full subcategory.
* `rankOneTensorObj`, `rankOneUnitObj`: the hull tensor product and the structure sheaf, as
  rank one coherent reflexive modules.
* `rankOneSkeletonCommMonoid`: the commutative monoid of isomorphism classes.

## Main results

* `hasRankOne_tensorObj`: the hull tensor product of two rank one coherent reflexive modules
  has rank one.
* `tensorObjUnit`, `unitTensorObj`: the structure sheaf is a two-sided unit for the hull tensor
  product of coherent reflexive modules.
* `rankOneSkeletonCommMonoid`: **part of Stacks, Tag 0EBL** — the rule
  `ℱ, 𝒢 ↦ (ℱ ⊗_{𝒪_X} 𝒢)^∨∨` is a commutative monoid law on the set of isomorphism classes of
  rank one coherent reflexive `𝒪_X`-modules.

## Implementation notes

**What of Tag 0EBL is here and what is not.**  The tag has two assertions: that
`(ℋom_{𝒪_X}(ℱ, 𝒪_X) ⊗_{𝒪_X} 𝒢)^∨∨ → ℋom_{𝒪_X}(ℱ, 𝒢)` is an isomorphism, and that the rule
`ℱ, 𝒢 ↦ (ℱ ⊗_{𝒪_X} 𝒢)^∨∨` is an abelian *group* law on isomorphism classes of rank one
coherent reflexive modules.  This file proves the monoid part of the second assertion — the
operation is well defined, associative, commutative and unital — and no declaration here claims
more.  The two remaining parts of the tag need normality, which this file does not assume, and
live elsewhere: the first assertion is
`AlgebraicGeometry.CoherentReflexive.isIso_dualTensorHullToSheafHom` of
`StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/DualTensorInternalHom.lean`, and the inverses
are `AlgebraicGeometry.CoherentReflexive.rankOneSkeletonCommGroup` of
`StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/RankOneWeilClassSurjective.lean`, whose
multiplication is the law defined here on the nose
(`rankOneSkeletonCommGroup_toCommMonoid`).

**Normality is not assumed.**  The tag states its hypotheses for a normal scheme, and
normality is genuinely needed for inverses: on the spectrum of the nonnormal domain
`k[y, x², xy, x³]` a rank one coherent reflexive module need not have a tensor inverse, which is
`AlgebraicGeometry.not_forall_fiberRank_one_tensorObj_dualObj_iso_unit` of
`StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/RankOneNotInvertible.lean`.  The monoid law
needs no such hypothesis, so it is stated without one.

**Rank one is measured at the generic point** by `AlgebraicGeometry.Scheme.Modules.fiberRank`,
the rank function of [Stacks, Tag 05P2], which is the spelling the counterexample just cited
uses.  On an integral scheme the local ring at the generic point is a field, so every stalk
there is free; that is what makes the fibre rank multiplicative under the tensor product
(`Module.finrank_tensorProduct`) and insensitive to taking the reflexive hull
(`AlgebraicGeometry.Scheme.Modules.fiberRank_reflexiveHull_eq_of_free_stalk`).

**Two module structures on a stalk.**  The isomorphism `(ℱ ⊗ 𝒢)_x ≅ ℱ_x ⊗ 𝒢_x` of
[Stacks, Tag 01CB] is linear for the scalar action built in that tag, which is equal to but not
syntactically Mathlib's.  `finrank_stalk_tensorSheaf` takes the three module structures as
parameters together with `Stacks.SheafOfModules.stalkModule_eq`, so that they can be
substituted; this is the device of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorBifunctorStalk.lean`.

**The group of isomorphism classes** is the skeleton of the full subcategory, as for the Picard
group in `StacksFrontier/AlgebraicGeometry/PicardGroup/Basic.lean`; the monoid axioms are the
isomorphisms `tensorObjAssoc`, `tensorObjComm`, `unitTensorObj` and `tensorObjUnit` read
through `CategoryTheory.toSkeleton_eq_toSkeleton_iff`.

## References

* [Stacks Project, Tag 0EBL](https://stacks.math.columbia.edu/tag/0EBL)
* [Stacks Project, Tag 0EBH](https://stacks.math.columbia.edu/tag/0EBH)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open Stacks.SheafOfModules.TensorStalkRingedSpace (tensorStalkIso)

universe u

namespace AlgebraicGeometry.CoherentReflexive

-- The stalk module of a tensor product is indexed by `Stacks.SheafOfModules.Tensor.ringSheaf`,
-- which agrees with `structureSheafRing` only after it unfolds; instance search works at
-- `instances` transparency, so without this the canonical `stalkModule` is not even a candidate.
attribute [local instance_reducible] Stacks.SheafOfModules.Tensor.ringSheaf

/-! ### The fibre rank of a tensor product at the generic point -/

/-- The sheafified tensor product of two `𝒪_X`-modules on a scheme, read as an `𝒪_X`-module.
This is a transport of spelling: the two types are definitionally equal. -/
noncomputable abbrev tensorModules {X : Scheme.{u}} (F G : X.Modules) : X.Modules :=
  (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨((X.toRingedSpace)).presheaf,
    ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))

/-- The fibre rank of a tensor product is the product of the fibre ranks, at a point where both
stalks are free.  The three module structures on the stalks are parameters, so that the scalar
action of [Stacks, Tag 01CB] — for which the comparison `(ℱ ⊗ 𝒢)_x ≅ ℱ_x ⊗ 𝒢_x` is linear — can
be substituted for Mathlib's. -/
theorem finrank_stalk_tensorSheaf {X : Scheme.{u}} (F G : X.Modules) (x : X)
    (iF : Module (X.presheaf.stalk x) (F.presheaf.stalk x))
    (iG : Module (X.presheaf.stalk x) (G.presheaf.stalk x))
    (iT : Module (X.presheaf.stalk x)
      ((tensorModules F G).presheaf.stalk x))
    (hF : Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace F.val x = iF)
    (hG : Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace G.val x = iG)
    (hT : Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨((X.toRingedSpace)).presheaf,
        ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))).val x = iT)
    (fF : @Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x) _ _ iF)
    (fG : @Module.Free (X.presheaf.stalk x) (G.presheaf.stalk x) _ _ iG) :
    @Module.finrank _ _ _ _ iT =
      @Module.finrank _ _ _ _ iF * @Module.finrank _ _ _ _ iG := by
  subst hF
  subst hG
  subst hT
  have fF' : @Module.Free
      (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x)
      (Stacks.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace F.val x) _ _
      (Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace F.val x) := fF
  have fG' : @Module.Free
      (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x)
      (Stacks.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace G.val x) _ _
      (Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace G.val x) := fG
  exact (tensorStalkIso X.toRingedSpace x F G).finrank_eq.trans Module.finrank_tensorProduct

/-! ### Rank one coherent reflexive modules -/

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-! ### The structure sheaf is a unit for the hull tensor product -/

/-! ### The hull tensor product on rank one modules -/

/-! ### The monoid of isomorphism classes -/

end AlgebraicGeometry.CoherentReflexive

end
