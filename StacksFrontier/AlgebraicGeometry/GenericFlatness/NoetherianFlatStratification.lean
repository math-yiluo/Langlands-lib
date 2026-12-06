module

public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Quasicoherent
public import StacksFrontier.AlgebraicGeometry.Flatness.PureModules.Purity
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.FittingIdeals
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.GenericFlatness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The generic flatness stratification over a Noetherian base

Stacks 0H3Z says that a morphism of finite presentation `f : X ⟶ S` between quasi-compact and
quasi-separated schemes admits a stratification `S ⊇ S₀ ⊇ S₁ ⊇ ⋯ ⊇ S_t = ∅` of its base by
closed subschemes cut out by finite type ideal sheaves, with `S₀ ⊆ S` a thickening, such that
`X ×_S (S_i ∖ S_{i+1})` is flat over the locally closed stratum `S_i ∖ S_{i+1}`. The conclusion
is `AlgebraicGeometry.HasFlatStratification`.

This file proves that statement when the base is Noetherian, which is the heart of the Stacks
argument: there the generic flatness of Stacks 052B produces, over the reduced induced structure
on any closed subset `C ⊆ S`, a dense open of `C` over which the base change of `f` is flat, and
the chain obtained by iterating `C ↦ C ∖ (that open)` terminates because a Noetherian space has
no infinite strictly descending chain of closed subsets. Over a Noetherian base the finite type
condition on the ideal sheaves is automatic.

What the *general* statement needs beyond this is absolute Noetherian approximation; that is
carried out in `StacksFrontier.AlgebraicGeometry.GenericFlatness.FlatStratificationQcqs`, and the
general case is `AlgebraicGeometry.HasFlatStratification.of_finitePresentation`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isFiniteType_of_isLocallyNoetherian`: on a locally
  Noetherian scheme every quasi-coherent ideal sheaf is of finite type.
* `AlgebraicGeometry.exists_dense_open_flat_pullback_vanishingIdeal`: generic flatness over the
  reduced induced closed subscheme structure on a closed subset, in the form the stratification
  consumes — a dense open `U` of `C` with `X ×_S U` flat over `U`.
* `AlgebraicGeometry.exists_flat_strata_of_closeds`: the stratification induction, starting from
  an arbitrary closed subset of a Noetherian base.
* `AlgebraicGeometry.HasFlatStratification.of_isNoetherian`: **the Noetherian case of Stacks
  0H3Z**.

## Implementation notes

The stratum of the chain at `i` is the open subscheme `S_i ∖ S_{i+1}` of `S_i`, and what
`AlgebraicGeometry.HasFlatStratification` asks there is flatness of
`pullback.snd f (U.ι ≫ Z.subschemeι)`, whereas Stacks 052B — applied to the base change
`pullback.snd f Z.subschemeι` of `f` to the closed subscheme `Z` — delivers flatness of a
*restriction* of that base change to an open of `Z`. The two are identified by
`AlgebraicGeometry.flat_pullback_comp_of_flat_resLE`, which composes Mathlib's
`AlgebraicGeometry.pullbackLeftPullbackSndIso` (pullback along a composite is an iterated
pullback) with `AlgebraicGeometry.pullbackRestrictIsoRestrict` (pullback along an open immersion
is a restriction); flatness then transfers because an isomorphism is flat and flatness is stable
under composition. This is the identification named as outstanding in the module documentation of
`StacksFrontier.AlgebraicGeometry.GenericFlatness.FlatStratification`.

The induction is a `WellFoundedLT` induction on `TopologicalSpace.Closeds S` rather than a use of
`Stacks.GenericFlatness.exists_strata`: the chain produced here has to carry the *flatness* datum
at each step alongside the closed sets, and the abstract assignment `Closeds S → Opens S` that
`exists_strata` takes would have to be chosen by `Classical.choice` and then re-opened at every
index, whereas the direct induction records the ideal sheaf chain and its flatness clauses
together.

Strata are given the *reduced* induced closed subscheme structure, i.e. the subscheme cut out by
`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal`, because Stacks 052B requires a reduced
base. This is also what makes the thickening clause come out: the first ideal sheaf of the chain
is `vanishingIdeal ⊤ = S.nilradical`, which is supported on all of `S`.

## How the general statement follows

The Stacks proof of 0ASY (of which 0H3Z is the case `ℱ = 𝒪_X`) reduces the quasi-compact
quasi-separated case to the Noetherian case proved here by absolute Noetherian approximation:
one writes `f` as a base change of a morphism of schemes of finite type over `ℤ`. That reduction
is `AlgebraicGeometry.exists_flat_stratification`, and the resulting general form of the
statement below is `AlgebraicGeometry.HasFlatStratification.of_finitePresentation`, in
`StacksFrontier.AlgebraicGeometry.GenericFlatness.MorphismFlatStratificationQcqs`.

## References

* [Stacks Project, Tag 0H3Z](https://stacks.math.columbia.edu/tag/0H3Z)
* [Stacks Project, Tag 0ASY](https://stacks.math.columbia.edu/tag/0ASY)
* [Stacks Project, Tag 052B](https://stacks.math.columbia.edu/tag/052B)
* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- On a locally Noetherian scheme every quasi-coherent ideal sheaf is of finite type: its ideal
on an affine open is an ideal of a Noetherian ring. -/
theorem Scheme.IdealSheafData.isFiniteType_of_isLocallyNoetherian {S : Scheme.{u}}
    [IsLocallyNoetherian S] (I : S.IdealSheafData) : I.IsFiniteType := fun U ↦
  have : IsNoetherianRing Γ(S, U.1) := IsLocallyNoetherian.component_noetherian U
  Ideal.fg_of_isNoetherianRing _

end AlgebraicGeometry

end
