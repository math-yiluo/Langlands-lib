module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
public import StacksFrontier.RingTheory.Nagata.CompleteLocalRing
public import StacksFrontier.RingTheory.Nagata.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Properties of the completion of a one-dimensional Nagata local ring

The completion of a reduced one-dimensional Nagata local ring at its maximal ideal is again
reduced, Nagata, local, and one-dimensional.

## Main results

* `IsLocalRing.isReduced_adicCompletion_maximalIdeal_of_isNagataRing` gives reducedness of the
  completion.
* `IsLocalRing.isNagataRing_adicCompletion_maximalIdeal` gives the Nagata property of the
  completion of a Noetherian local ring.
* `AdicCompletion.isLocalRing_of_fg` gives locality of the completion.
* `IsLocalRing.ringKrullDim_adicCompletion_maximalIdeal` says that completion preserves Krull
  dimension.

Together with `AdicCompletion.isNoetherianRing` and `AdicCompletion.isAdicComplete_of_fg` these
say that the completion of a reduced one-dimensional Nagata local ring is a reduced Noetherian
complete local ring of dimension one.

## References

* [Stacks Project, Tag 0C3V](https://stacks.math.columbia.edu/tag/0C3V)
* [Stacks Project, Tag 0C1R](https://stacks.math.columbia.edu/tag/0C1R)
-/

@[expose] public section

namespace IsLocalRing

open IsLocalRing

/-- The maximal-ideal-adic completion of a Noetherian local ring is a Nagata ring. -/
@[stacks 0C3V "completion_properties"]
public theorem isNagataRing_adicCompletion_maximalIdeal
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    StacksIsNagataRing (AdicCompletion (maximalIdeal A) A) :=
  StacksIsNagataRing.of_isPrecomplete_maximalIdeal

/-- Completion of a Noetherian local ring at its maximal ideal preserves Krull dimension. -/
@[stacks 0C3V "completion_properties"]
public theorem ringKrullDim_adicCompletion_maximalIdeal
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim A :=
  (_root_.ringKrullDim_adicCompletion_maximalIdeal (A := A)).symm

end IsLocalRing
