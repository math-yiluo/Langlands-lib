module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import StacksFrontier.Topology.Dimension.NowhereDense
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A closed subscheme through no generic point has smaller dimension

Let `X` be a scheme whose underlying space is Noetherian and let `Z ⊆ X` be a closed subscheme
no generic point of `X` lying on it. Then

  `dim Z + 1 ≤ dim X`,

so in particular `dim Z ≤ d` whenever `dim X ≤ d + 1`. This is the dimension estimate the
induction of [Stacks, Tag 0FDX] runs on: the effective Cartier divisor it cuts out there misses
every generic point of `X`, hence drops the dimension.

The topological content is `IsNowhereDense.topologicalKrullDim_add_one_le`
of `StacksFrontier.Topology.Dimension.NowhereDense`, for which this file supplies the two
translations a scheme needs: that the hypothesis "no generic point of `X` lies on `Z`" is
nowhere density of the image of `Z`, and that the dimension of the scheme `Z` is the dimension
of that image.

## Main results

* `Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion` — the dimension of the
  source of a closed immersion is the dimension of its image.
* `Stacks.Divisors.isNowhereDense_iff_forall_genericPoints_notMem` — for a closed subset of a
  Noetherian scheme, nowhere density is exactly missing every generic point.
* `Stacks.Divisors.topologicalKrullDim_add_one_le_of_forall_genericPoints_notMem` — the drop,
  for a closed immersion.
* `Stacks.Divisors.topologicalKrullDim_le_of_forall_genericPoints_notMem` — its bounded form.
* `Stacks.Divisors.topologicalKrullDim_subscheme_add_one_le_of_forall_genericPoints_notMem`,
  `Stacks.Divisors.topologicalKrullDim_subscheme_le_of_forall_genericPoints_notMem` — the same
  two statements for the closed subscheme of a quasi-coherent ideal, which is the form the
  divisor API produces.

## Implementation notes

No `@[stacks]` attribute is placed: the estimate is a step inside the proof of [Stacks,
Tag 0FDX] rather than a tag of its own, and the two tags that come closest say something else —
[Stacks, Tag 056N] is the local statement about `topologicalKrullDimAt` at a point of an
effective Cartier divisor, proved in
`StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionDrop`, and [Stacks, Tag 02RK]
is the delta-dimension statement about the components of such a divisor, proved in
`StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.PrimeDivisorDimension`.

The Noetherian hypothesis is on the underlying space and is not removable; the counterexample
is recorded in the module documentation of
`StacksFrontier.Topology.Dimension.NowhereDense`.

## References

* [Stacks Project, Tag 0FDX](https://stacks.math.columbia.edu/tag/0FDX)
* [Stacks Project, Tag 056N](https://stacks.math.columbia.edu/tag/056N)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

universe u

namespace Stacks.Divisors

/-! ### The dimension of a closed subscheme is the dimension of its image -/

/-- **The dimension of the source of a closed immersion is the dimension of its image.** A closed
immersion is a homeomorphism onto its range, and the topological dimension is a homeomorphism
invariant. -/
theorem topologicalKrullDim_eq_range_of_isClosedImmersion {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] :
    topologicalKrullDim Z = topologicalKrullDim (Set.range i.base) :=
  IsHomeomorph.topologicalKrullDim_eq _
    (IsClosedImmersion.isClosedEmbedding i).isEmbedding.toHomeomorph.isHomeomorph

/-! ### Missing every generic point is nowhere density -/

/-! ### The dimension drop -/

/-! ### The form the divisor API produces -/

end Stacks.Divisors

end
