# Commutators at a rational base point

These are intermediate statements for the inner comparison in Labesse,
*Stable twisted trace formula, elliptic terms*, IV.1 and IV.2.1, pp. 509–510
and 513–514. They separate the effect of translating by the base point
on the two covering tori from the comparison of enlarged representatives.

`RationalCommutatorsStatement` uses the rational prenorm, resolutions,
alignment, correction, induced class transport and arbitrary enlargements of
[`RationalMatchingStatement`](RationalMatching.md). Fix any
[geometric maps](RationalGeometricMaps.md) for the alignment. Use their
comparison on tests and take any [diagonal factorization](DiagonalFactors.md)
at the constant point of $i'(A.k)w$ satisfying the two defect equations and
the two Galois identities of `Covers.Base`.

The conclusion is [`Covers.Commutators`](AlignedFactorization.md).
There must be a single toral extension of the correction to the enlarged
torus. Acting by the Galois translate of a stable torus point on $k_σ$
multiplies it on the right by the image of a covering torus point whose
class is the extended correction on the original input. In the ambient
formula one acts on the lift of $k_σ$. The class of the right factor
before inclusion is the product of the image of the extended correction
and the correction on the quotient torus.

`RationalMatchingReductionStatement` says this suffices for
`RationalMatchingStatement`. The geometric maps give the matching relation.
Diagonal factors of trivial class allow one to verify the base conditions
and eliminate the base quotient coordinate. Thus the commutators account
for the remaining two terms of the aligned product calculation.
