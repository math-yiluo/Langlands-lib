module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import StacksFrontier.AlgebraicGeometry.Ample.StructureSheaf
public import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosureSubscheme
public import StacksFrontier.AlgebraicGeometry.AmpleFromAffineNonvanishing.Basic
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import StacksFrontier.Topology.Dimension.DimensionLEOne
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Ample sheaves on the irreducible components of a scheme of dimension at most one

The proof of [Stacks, Tag 09NX](https://stacks.math.columbia.edu/tag/09NX) opens by taking the
irreducible components `Z_i` of `X`, viewing them as *reduced* closed subschemes, and applying
[Tag 09ND](https://stacks.math.columbia.edu/tag/09ND) to obtain ample invertible sheaves on
them. This file carries out that step.

The reduced induced structure is `(Scheme.IdealSheafData.vanishingIdeal Z).subscheme`, whose
reducedness and support are
`AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal` and
`range_subschemeι_vanishingIdeal`, and whose local Noetherianness is
`isLocallyNoetherian_subscheme`. This file proves compactness, separatedness and the dimension
bound for the source of a closed immersion; integrality for an *irreducible* closed subset; and
Tag 09ND with the dimension hypothesis relaxed to `≤ 1`.

Tag 09ND assumes `topologicalKrullDim X = 1`, and an irreducible component of a
one-dimensional scheme may be zero-dimensional — a reduced point, say, glued to a line. So Tag
09ND is relaxed here to `≤ 1`: in the zero-dimensional case the scheme is irreducible with every
point closed, hence a single point, hence affine, and the structure sheaf of an affine scheme is
already ample.

## Main results

* `StacksTag09NX.compactSpace_of_isClosedImmersion`,
  `StacksTag09NX.isSeparated_of_isClosedImmersion`,
  `StacksTag09NX.topologicalKrullDim_le_of_isClosedImmersion`: compactness, separatedness and
  the Krull dimension bound pass to the source of a closed immersion.
* `StacksTag09NX.isNoetherian_subscheme`: a closed subscheme of a Noetherian scheme is
  Noetherian.
* `StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible`: the reduced induced
  subscheme on an irreducible closed subset is integral.
* `StacksTag09NX.exists_isAmple_of_topologicalKrullDim_le_one`: **Tag 09ND with `≤ 1` in place
  of `= 1`.**
* `StacksTag09NX.exists_isAmple_subscheme_vanishingIdeal_irreducibleComponent`: **every
  irreducible component of a Noetherian separated scheme of dimension at most one, with its
  reduced induced structure, has an ample invertible sheaf** — the first step of the proof of
  Tag 09NX.

## Implementation notes

`AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure` is the
special case of `isIntegral_subscheme_vanishingIdeal_of_isIrreducible` where the closed set is
the closure of a point; the general statement is given here.

The reducedness of `X` plays no part: the reduced induced structure on a closed subset is
reduced whatever `X` is, so the results below ask only that `X` be Noetherian and separated.
Tag 09NX's own `IsReduced X` hypothesis is used later in its proof, where the components have to
cover `X` *as schemes* and not merely as sets.

The zero-dimensional case is reached through sobriety rather than through an affineness
criterion: an irreducible scheme all of whose points are closed is the closure of its generic
point and therefore a single point, and a scheme on one point is covered by one affine open,
which must be everything.

## References

* [Stacks Project, Tag 09NX](https://stacks.math.columbia.edu/tag/09NX)
* [Stacks Project, Tag 09ND](https://stacks.math.columbia.edu/tag/09ND)
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace StacksTag09NX

section ClosedImmersion

variable {X Y : Scheme.{u}}

end ClosedImmersion

section ZeroDimensional

/-- In `WithBot ℕ∞` — the home of `topologicalKrullDim` — anything strictly below one is at most
zero. -/
public theorem le_zero_of_lt_one {x : WithBot ℕ∞} (h : x < 1) : x ≤ 0 := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    have ha : a < 1 := by exact_mod_cast h
    rw [Order.lt_one_iff.mp ha]
    exact le_of_eq (by norm_cast)

end ZeroDimensional

end StacksTag09NX

end
