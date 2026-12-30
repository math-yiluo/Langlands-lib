# Comparing the normalization of stabilizer measures along a refinement

`enlargementIndependenceReduction` proves
`EnlargementIndependenceReductionStatement`. It assumes the connected
Tamagawa and transport statements, existence of a common refinement,
compatibility of connected Tamagawa integration with central torus quotients,
and compatibility of the relative densities at one place. The proof reduces
the comparison to `enlargementProjectionReduction`.

## Propagation from uniqueness

`AdelicPair.all_of_transport_unique` applies to any predicate $T$ of a
representative which holds at the identity and is preserved in both directions
by conjugation steps and one-place steps. Take the unique transported family
$m$. Multiply $m_x$ by $1$ where $T(x)$ holds and by $2$ elsewhere. This still
gives two-sided Haar measures, with the prescribed initial measure. The
conjugation rule still holds because the two multipliers coincide. For the
density comparison, keep the original charts. Both real tube masses acquire
the same nonzero factor, which cancels in the ratio even if the denominator
vanishes. Thus the new family is transported. By uniqueness it equals $m$.
A compact identity neighborhood in each closed stabilizer has positive finite
mass, so no multiplier can be $2$.

## Projection and initial normalization

For a refinement $Q\to P$, the inverse image property on all test schemes
identifies membership in $A_Q$ with membership of the projection in $A_P$.
This projects invariant representatives, identifies the inverse images of
stabilizers, and gives the equivalence of presentations using compatibility
with the two inclusions of the original group. Projection commutes with
extension to geometric adeles and preserves conjugation steps.

Fix the connected Tamagawa measure $dk$ of the kernel torus, and transported
families $m,n$ for $Q,P$. For $T(x)$ use the `Integrates` identity with $dk$
and the pushforwards to the ambient groups of $m_x$ and $n_{\pi x}$. At the
identity the transport rules identify the latter measures with pushforwards
of the connected measures on $A_Q,A_P$. Pull an averaged pair of test
functions back to these two subgroups. The square and the identification of
kernels give the averaging formula there. If a point of $A_P$ lies in the
ambient adelic image, any lift is in $A_Q$ by the inverse image condition
and maps to the required point by injectivity of $A_P\to H_P$. Thus the
vanishing condition off the image holds as well. Connected Tamagawa
integration for the subgroup sequence proves $T$ at the identity.

Conjugation by an adelic point commutes with kernel integration by centrality,
and conjugation by its projection preserves the image and its complement.
The transport rules therefore give the forward implication for a conjugation
step. Use the inverse element for the converse. For a one-place step,
`CentralDensityStepStatement` gives equality of the projected away subgroups,
so both one-place transport rules apply. Its integral implication gives the
forward direction and swapping the representatives gives the converse.
Propagation now gives $T(x)$ for every $x$.

## The same kernel in the two quotient formulas

The torus represents the fppf kernel. Its smoothness and connectedness give
a smooth surjection with geometrically connected fibres. Adelic openness
follows from `AdelicGroupPoints.isOpenMap_of_smooth_surjective_geometricallyConnected`.
The average of a nonnegative measurable function is measurable as a function
of the point upstairs by integration in the torus variable. It is constant on
fibres by translation invariance. The measurable surjection from the Polish
adelic group to the open range therefore gives a measurable function there,
which extends by zero.

`CentralSequence.sameKernel` pushes $dk$ to the kernel of the actual adelic
homomorphism. Connected Tamagawa integration supplies the ambient formula.
For a proposed average on the target stabilizer, the measurable ambient
average restricts to that function. Indeed, a lift of a point of the stabilizer
belongs to the source stabilizer, and off the image both functions vanish.
Applying $T(x)$ now gives the second formula with the same kernel measure.
This proves `AdelicPair.Projects` for each refinement. The two projections
from the common enlargement meet the hypotheses of the projection reduction,
which gives the conclusion for the original topology and measure.
