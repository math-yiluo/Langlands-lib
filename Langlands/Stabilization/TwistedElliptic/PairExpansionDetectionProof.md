# Detecting an elliptic class with a nonnegative test

`pairExpansionDetection` proves `PairExpansionDetectionStatement`.
The argument applies the rational and special block formulas of the
Library's treatment of Labesse, *Stable twisted trace formula, elliptic
terms* (2004), V.1–V.3.

## A positive orbital integral

Translate a nonnegative smooth adelic kernel positive at the identity
to a chosen rational point. For the trivial character the fixed central
average has nonnegative real part everywhere. Where the test is positive,
the integrand is positive on an open neighborhood of the identity in
the positive twisted centre. Its Haar measure gives this neighborhood
positive mass.

The inverse image of the positivity set under the twisted orbit map is
open in the adelic group. Its image in the orbit quotient is open and
has positive measure if it contains the identity coset. The formula
for the orbital integrand in `OrbitalConverges` gives positivity there
without requiring a continuous choice of representatives. Both integrals
are integrable by `RationalExpansionStatement`.

## From rational kernels to stable representatives

Choose representative systems $\Gamma$ and $S$ and a class map $r$
from `ellipticClasses`. In each rational block the kernel terms have
nonnegative real parts by the orbital argument and positivity of the
Tamagawa covolumes. The denominator $\widetilde\iota$ is positive by
`stableIndex`. The neutral cohomology class gives a kernel index $k$
at any chosen $p\in S$. A test positive at the adelic point of
$r(p,k)$ therefore gives a strictly positive real part for the block
at $p$.

`rationalSummability_of_expansion` and `rationalBlocks_of_summability`
justify both levels of summation. Taking real parts commutes with
these sums. It follows that for **every nonempty subset** of $S$ there
is a test with strictly positive real part of the sum of its rational
blocks. This uses neither isolation of the chosen class by the support
nor finiteness of the subset.

## Detection and the pair expansion

Suppose some rational elliptic point lacks a special prenorm. Its
representative in $S$ also lacks one, since
`TwistedInnerForm.specialPrenorm_of_stablyConjugate` transports a
prenorm back to the original point. Apply the preceding result to the
subset of all omitted representatives. `EllipticMeasures.block_eq`
expresses each rational block as the corresponding character block
times a common scalar. The vanishing hypothesis for the trivial character
would therefore force the positive sum to vanish. The rational and
stable measures needed here exist by `RationalExpansionStatement` and
`StableMeasures.exists_of_measures`.

Conversely, existence of special prenorms on the elliptic locus makes
the omitted subtype empty. Combining this equivalence with
`prestabilization_of_poisson` and `pairExpansionCriterion` proves the
second equivalence. Finally, `ellipticPrenorms_of_singular` shows how
`regularPrenorm` reduces the existence assertion to points without a
regular model.
