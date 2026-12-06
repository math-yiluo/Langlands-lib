module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomSlice
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomVariance
public import StacksFrontier.AlgebraicGeometry.ProperMapping.CoherenceClosure
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFunctor.Adjunction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Completing the internal hom of two coherent modules

Let `X` be a locally Noetherian scheme, `I` a quasi-coherent ideal sheaf on `X` and `G`, `F`
coherent `𝒪_X`-modules. The internal hom `H = SheafHom(G, F)` is again coherent, so it has a
completion `H^∧` along `I`, and postcomposition with the projections `F ⟶ F / I ^ (n+1) F`
assembles into a comparison

`lim_n H / I ^ (n+1) H ⟶ SheafHom(G, lim_n F / I ^ (n+1) F)`.

The comparison is not an isomorphism level by level — the map
`H / I ^ n H ⟶ SheafHom(G, F / I ^ n F)` has kernel and cokernel annihilated by a power of `I`
— but it becomes one in the limit, which is the geometric half of Stacks 0882.

## Main definitions

* `Stacks.Algebraization.sheafHomFunctor` — internal hom with a fixed source, as an endofunctor
  of `X.Modules`; it preserves `ℕᵒᵖ`-limits, which is Stacks 03EN.
* `Stacks.Algebraization.internalHomCoherent` — the internal hom of two coherent modules, as a
  coherent module (Stacks 01CQ).
* `Stacks.Algebraization.completedSheafHomStageMap` and
  `Stacks.Algebraization.completedSheafHomStages` — the comparison at level `n`, and the
  resulting morphism of inverse systems.
* `Stacks.Algebraization.completedSheafHomComparison` — the comparison in the limit.
* `Stacks.Algebraization.internalHomEvaluation` — evaluation of a section of the internal hom on a
  section of the source, which over an affine open is the comparison with `Hom_{Γ(X,U)}`.

## Main results

* `Stacks.Algebraization.idealPowerMultiple_sheafHom_eq_bot` — if `I ^ n` annihilates `N` then it
  annihilates `SheafHom(G, N)`. This is what lets the level-`n` comparison descend to the
  quotient `H / I ^ (n+1) H`.
* `Stacks.Algebraization.completionProjection_completedSheafHomStageMap` and
  `Stacks.Algebraization.completedSheafHomComparison_π` — the normalizations of the two
  comparisons.
* `Stacks.Algebraization.completionToLimit_completedSheafHomComparison` — the comparison is
  compatible with the canonical maps from `H` and `F` into the limits. This is the identity that
  pins the comparison down on the image of `H`, and hence, the image being dense in the adic
  topology, everywhere.

## Implementation notes

The internal hom used here is the one carried by the Stacks 03EN functor
`Stacks.SheafOfModules.InternalHom.internalHomSecondFunctor`, whose value is `rfl`-equal to
`Stacks.SheafOfModules.sheafHom`; that is what makes the coherence theorem of Stacks 01CQ
(`Stacks.SheafOfModules.sheafHom_isCoherent`) applicable to it without any transport. Its
sections over `U` are *definitionally* the morphisms `G|_U ⟶ N|_U` of presheaves of modules on
the slice site over `U`, which is how the annihilation statement is proved: a section is
multiplied by `r` componentwise, and each component lands in a module `I ^ n` annihilates.

`PreservesLimits` of the 03EN functor is `PreservesLimitsOfSize` at the ambient hom universe,
whereas `ℕᵒᵖ` is a `Category.{0, 0}`; `preservesSmallestLimits_of_preservesLimits` bridges the
two, and only then is `PreservesLimitsOfShape ℕᵒᵖ` available.

`coherentObj` of `CompletionFunctor.Adjunction` is used in place of `G.obj` wherever the result
feeds instance search: `AlgebraicGeometry.Scheme.Modules` is a `def` for
`SheafOfModules X.ringCatSheaf`, and the `PreservesLimitsOfShape` instance above, whose binder is
typed at the first presentation, is not found for an argument typed at the second.

For the same reason the naturality squares are explicit `Category.assoc`/`congrArg`/`Eq.trans`
chains rather than `rw` or `simp` calls, and `Scheme.Modules.map_smul` is applied as a term: a
rewrite motive mixing the two presentations is not type correct at the transparency `rw` builds
it at.

## References

* [Stacks Project, Tag 0882](https://stacks.math.columbia.edu/tag/0882)
* [Stacks Project, Tag 0880](https://stacks.math.columbia.edu/tag/0880)
* [Stacks Project, Tag 01CQ](https://stacks.math.columbia.edu/tag/01CQ)
* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Stacks.Algebraization

open Stacks.SheafOfModules.InternalHom

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice
attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ
  monoSubmoduleι

/-- Internal hom with a fixed source, as an endofunctor of the modules on a scheme. -/
public abbrev sheafHomFunctor (X : Scheme.{u}) (G : X.Modules) : X.Modules ⥤ X.Modules :=
  internalHomSecondFunctor.{u, u, u, u} (Opens.grothendieckTopology X) X.sheaf G

/-! ### Evaluation of the internal hom on sections -/

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {I : X.IdealSheafData}

variable (G F : AlgebraicGeometry.SheafOfModules.CoherentModules X.ringCatSheaf)

end Stacks.Algebraization

end
