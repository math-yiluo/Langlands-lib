# The ordinary trace from normalization on a finite block

In the spectral splitting of Arthur, *A stable trace formula I. General
expansions*, §3, the full outside coefficient is paired with the ordinary
induced trace. This module derives the trace identification for the
operator families of `OutsideSplitForward` from their forward comparisons.

`ShiftRatios.fixed_at_zero` evaluates every factor of the chamber product
at the origin using the two regular normalized shifts. The product is one.
Given `ForwardRays` on any Levi space, evaluate the forward block action
at zero. The input basis vector and its image under the chamber operator
have the same image under the injective forward map at zero. Transporting
back by the isometry proves `ForwardRays.origin` for each vector in the
test block, on the set where the comparison holds.

`ForwardRays.atBot` constructs comparison data on the zero subspace with
the same domain. Every parameter there extends to zero. The scalar
quotient is represented by the constant one, and one can retain the
original source coordinates and vector, with identity matrices and
identity forward maps. The action relation follows from `origin`.

The central space may have positive dimension. `inducedValue_central`
from `DiagonalSections` evaluates the induced scalar at the central space
by a single chamber at zero. Applied to the block entries and combined
with `origin` it gives `ForwardRays.inner_central`. For a trace-class
action fixed by projection onto the block on both sides, the finite
trace formula `trace_on_block` now gives `ForwardRays.trace_central`.
The same trace is obtained by composing the action with the central
block weight or with the identity.
