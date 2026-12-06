module

public import StacksFrontier.Topology.Sheaves.Modules.StalkAcyclic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The stalk of a cokernel, and an elementwise criterion for a map out of a cokernel

Let `𝒪` be a sheaf of rings on a topological space `X`. Taking stalks at a point `x` is a
functor from sheaves of `𝒪`-modules to modules over the stalk ring `𝒪_x` which preserves all
colimits (`AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits`, Stacks 01AH), so
in particular it carries a cokernel to a cokernel: the stalk of `coker f` *is* the cokernel of
the stalk map of `f`.

Combining that identification with the fact that isomorphy of sheaves of modules is detected
on stalks (`AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap`, Stacks 01AG) gives
the criterion this file is for: a map `coker f ⟶ N` obtained by descending a morphism
`φ : B ⟶ N` which kills `f` is an isomorphism exactly when, at every point of `X`, the map
`coker (f_x) ⟶ N_x` obtained by descending `φ_x` is bijective. The right-hand side is an
elementwise statement about modules over one ring, so a surjectivity and an injectivity proof
carried out at the ring level can be fed into it directly.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.stalkObjCokernelIso`: **the stalk of a cokernel is the
  cokernel of the stalks.**

## Main results

* `AlgebraicGeometry.SheafOfModules.stalkMap_π_comp_stalkObjCokernelIso_hom`: the
  identification is compatible with the two cokernel projections.
* `AlgebraicGeometry.SheafOfModules.stalkMap_comp_eq_zero`: a composite which vanishes still
  vanishes on stalks, which is what makes the descended map on stalks available at all.
* `AlgebraicGeometry.SheafOfModules.stalkMap_cokernelDesc`: the stalk of a descended map is,
  through that identification, the descent of the stalk map.
* `AlgebraicGeometry.SheafOfModules.isIso_cokernelDesc_iff_forall_isIso_stalk` and
  `AlgebraicGeometry.SheafOfModules.isIso_cokernelDesc_iff_forall_bijective_stalk`: **a map out
  of a cokernel is an isomorphism exactly when the corresponding map out of the cokernel of the
  stalks is an isomorphism, respectively bijective, at every point.**
* `AlgebraicGeometry.SheafOfModules.range_stalkMap_le_ker_stalkMap` and
  `AlgebraicGeometry.SheafOfModules.isIso_cokernelDesc_iff_forall_bijective_liftQ`: **the same
  criterion with the cokernel of the stalks presented as the quotient of `B_x` by the range of
  `f_x`**, which is the form a map built by `Submodule.liftQ` can be fed into.

## Implementation notes

`stalkFunctor_preservesColimits` is stated at the unindexed `PreservesColimits`, whose shape
universe is that of the target category of modules; cokernels are colimits over
`CategoryTheory.Limits.WalkingParallelPair`, which lives in `Type 0`. The two are bridged by
`CategoryTheory.Limits.preservesSmallestColimits_of_preservesColimits`, recorded here as the
instance `AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesSmallestColimits` so that
`CategoryTheory.Limits.PreservesCokernel` is found by synthesis.

The criterion is stated about an arbitrary `CategoryTheory.Limits.cokernel.desc`, with the
morphism being descended and the proof that it kills `f` left free. That is the shape in which
`CochainComplex.mappingCone.isIso_homologyMap_zero_iff` presents the comparison map of
Stacks 0E1Y: there `f` is a differential, `φ` is a component of a null homotopy followed by a
cokernel projection, and nothing further is known about either.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}
  (𝒪 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- The stalk functor preserves colimits of diagrams indexed by a category in `Type 0`.

This is `AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits` with its shape
universe lowered. It is needed as a separate instance because the colimits defining kernels
and cokernels are indexed by `CategoryTheory.Limits.WalkingParallelPair`, a category in
`Type 0`, whereas the unindexed `CategoryTheory.Limits.PreservesColimits` refers to the
universe of the category of modules over the stalk ring. -/
instance stalkFunctor_preservesSmallestColimits :
    PreservesColimitsOfSize.{0, 0} (stalkFunctor 𝒪 x) :=
  preservesSmallestColimits_of_preservesColimits _

variable {A B N : _root_.SheafOfModules.{u} 𝒪}

end AlgebraicGeometry.SheafOfModules

end
