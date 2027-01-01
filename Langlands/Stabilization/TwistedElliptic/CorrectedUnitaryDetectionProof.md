# Signed detection at the unitary identity

`correctedUnitaryDetection` proves `CorrectedUnitaryDetectionStatement`.
It constructs one trial inside any prescribed neighbourhood of the identity.
The proof takes the stable measures from `StableMeasures.exists_of_transport`
and the rational detection properties from `Trial.detected`.

## Controlling cancellation

For an elliptic rational point $p$, an enlargement giving a normalized
coset measure presents the quotient by the stabilizer. Restrict its quotient
map to the original group, and take the coset above the image of the adelic
identity. The identity is a section of this coset. Evaluating `HasEndpoint`
on that section shows that the endpoint is the adelic image of $p$.

Choose one system of normalized stable measures. By `kappaOrbital` the sign
is locally constant on the coset space, so the cosets whose sign differs
from that of the identity coset form a closed set. Its endpoint image is
closed by properness. The sign depends only on the endpoint, so this image
omits the adelic image of $p$. Its complement gives a neighbourhood with a
sign constraint involving only the endpoint and sign functions. This is why
the same neighbourhood works for every subsequent choice of measure.

For the trivial character the pairing is one for every resolution. On a
test supported in this neighbourhood, `Kappa.trivial_orbital_ne` takes the
constant sign out of the integral. For each normalized coset measure the
pullback is continuous and compactly supported by properness. The measure
is finite on compact sets and positive on nonempty open sets by
`AdelicPair.regular_invariant_of_measures`. The real part of the pullback
is nonnegative and positive at the identity coset, hence has positive
integral. Taking real parts commutes with integration, and multiplication
by the sign preserves nonvanishing.

## Choosing the trial

At $p=1$ intersect the sign neighbourhood with the prescribed neighbourhood
and the open set from `trial_exists` disjoint from the special locus.
Choose an open identity neighbourhood inside this intersection and use
`EllipticStabilization.test_near` to replace the trial's test there. Its
real part satisfies the preceding positivity conditions. Finally the
chart's fixed split centre is trivial, so every translate in the average
is the original test. By `Kappa.fixedAverage_orbital` the averaged integral
is the raw integral scaled by the total Haar mass of this compact group.
This mass is finite and positive, giving the second nonvanishing.
