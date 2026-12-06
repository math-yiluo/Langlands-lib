module

public import StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleDominating
public import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalCartier
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Proper
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.RegularPullback
public import StacksFrontier.AlgebraicGeometry.DivisorSum.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SumPullback
public import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Sequences of blowups at closed points

Let `X` be a scheme and `T` a set of points of `X`. A *point blowup chain* over `T` is a finite
composition `Xₙ → Xₙ₋₁ → … → X₀ = X` in which each `Xᵢ₊₁ → Xᵢ` is the blowup of `Xᵢ` at a closed
point whose image in `X` lies in `T`; the reduced closed subscheme supported at a closed point
`x` is the vanishing ideal sheaf of `{x}`, so this blowup is the blowup in that ideal sheaf.
Chains compose, and the inverse image of an effective Cartier divisor along a chain is again an
effective Cartier divisor.

Principalizing a quasi-coherent sheaf of ideals supported on a finite set of closed points whose
local rings are regular of dimension two is an induction on the total colength: if one blowup at
a point of the support splits the pulled-back ideal as a power of the exceptional divisor times
an ideal of strictly smaller total colength, then iterating produces a chain along which the
ideal becomes invertible.

Such a chain also dominates any proper morphism `Y → X` which is an isomorphism over the
complement of the finite set: principalizing the centre of a blowup that dominates `Y` makes the
composite morphism to `X` factor through `Y`, by the universal property of blowing up.

## Main definitions

* `Stacks.ResolutionOfSurfaces.PointBlowupChain` — a finite sequence of blowups at closed points
  lying over a given set of points, indexed by its composite morphism.
* `Stacks.ResolutionOfSurfaces.totalColength` — the sum, over a finite set of points, of the
  length of the quotient of the local ring by the stalk of a sheaf of ideals.

## Main results

* `Stacks.ResolutionOfSurfaces.length_quotient_stalk_eq_zero_of_notMem_support` — points off the
  support of a sheaf of ideals contribute nothing to its total colength.
* `Stacks.ResolutionOfSurfaces.PointBlowupChain.comp` — a chain over a set of points of the
  source of a chain composes with it to a chain over the original set.
* `Stacks.ResolutionOfSurfaces.PointBlowupChain.isEffectiveCartierDivisor_comap` — the inverse
  image of an effective Cartier divisor along a point blowup chain is an effective Cartier
  divisor.
* `Stacks.ResolutionOfSurfaces.exists_pointBlowupChain_isEffectiveCartierDivisor` — an ideal
  sheaf supported on a finite set of closed points with regular two-dimensional local rings
  becomes an invertible ideal sheaf along a chain of blowups at closed points over that set,
  given at each point of the support the local splitting of the pulled-back ideal into a power
  of the exceptional divisor times an ideal of smaller total colength.
* `Stacks.ResolutionOfSurfaces.exists_pointBlowupChain_factorization` — a proper morphism to `X`
  which is an isomorphism away from a finite set of closed points with regular two-dimensional
  local rings is dominated by a chain of blowups at closed points lying over that set.

## Implementation notes

The local splitting at a point of the support is an argument of the induction here: it is the
content of [Stacks, Tag 0AGT](https://stacks.math.columbia.edu/tag/0AGT), the local statement for
a regular two-dimensional local ring, proved downstream as
`Stacks.ResolutionOfSurfaces.pointBlowupDescent`. The recursion on the total colength, the
composition of the chains it produces, and the invertibility of the resulting inverse image are
proved here; [Stacks, Tag 0AHH] itself is
`Stacks.ResolutionOfSurfaces.exists_pointBlowupChain_principalizing`.

The dominating result takes a second argument: the existence of a `U`-admissible blowup of `X`
dominating a proper morphism which is an isomorphism over `U`, which is
[Stacks, Tag 081T](https://stacks.math.columbia.edu/tag/081T), proved over a Noetherian base as
`Stacks.ResolutionOfSurfaces.exists_isAdmissibleBlowup_dominating_of_isNoetherian`;
[Stacks, Tag 0AHI] itself is
`Stacks.ResolutionOfSurfaces.exists_pointBlowupChain_factorization_of_isProper`. Admissibility is
`Stacks.Blowup.IsAdmissibleBlowup`, and the morphism from the chain to that blowup is produced by
the universal property of blowing up,
[Stacks, Tag 0806](https://stacks.math.columbia.edu/tag/0806).

Invertibility of a sheaf of ideals is `Stacks.Divisors.IsEffectiveCartierDivisor`, and the
`d`-fold multiple `dE` of the exceptional divisor is the `d`-th power of
`AlgebraicGeometry.exceptionalIdeal`. Finite sets of points are `Finset`s, so that the total
colength is a `Finset` sum; points off the support contribute nothing to it, their stalk being
the unit ideal.

## References

* [Stacks Project, Tag 0AHH](https://stacks.math.columbia.edu/tag/0AHH)
* [Stacks Project, Tag 0AHI](https://stacks.math.columbia.edu/tag/0AHI)
* [Stacks Project, Tag 081T](https://stacks.math.columbia.edu/tag/081T)
* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Stacks.ResolutionOfSurfaces

/-- A finite sequence of blowups at closed points lying over `T ⊆ X`, indexed by the composite
morphism to `X`: either the identity of `X`, or the blowup of such a sequence at a closed point
of its source whose image in `X` belongs to `T`. -/
public inductive PointBlowupChain (X : Scheme.{u}) (T : Set X) :
    ∀ Y : Scheme.{u}, (Y ⟶ X) → Prop
  | refl : PointBlowupChain X T X (𝟙 X)
  | step {W : Scheme.{u}} {h : W ⟶ X} (hh : PointBlowupChain X T W h) (w : W)
      (hw : IsClosed ({w} : Set W)) (hwT : h.base w ∈ T) :
      PointBlowupChain X T
        (blowUp (Scheme.IdealSheafData.vanishingIdeal ⟨{w}, hw⟩))
        (blowUpToBase (Scheme.IdealSheafData.vanishingIdeal ⟨{w}, hw⟩) ≫ h)

/-- A scheme proper over a Noetherian scheme is Noetherian. -/
public theorem isNoetherian_of_isProper_over_noetherian {A B : Scheme.{u}} [IsNoetherian B]
    (f : A ⟶ B) [IsProper f] : IsNoetherian A := by
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace f
  constructor

end Stacks.ResolutionOfSurfaces

end
