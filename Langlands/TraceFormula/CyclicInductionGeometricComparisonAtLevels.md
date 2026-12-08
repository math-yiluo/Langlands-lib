# A common geometric trace comparison at all larger finite levels

`CyclicInductionGeometricComparisonAtLevelsStatement` concerns cyclic
Galois extensions `L/K` of prime degree `l + 1` in a common universe.
The upper rank is `m + 1` and the lower rank is `(m + 1) * (l + 1)`.
The hypotheses include the cyclic induction fundamental lemma, a
unitary norm-kernel Hecke character, a basis for restriction of
scalars and a nonzero transfer-factor scalar satisfying the sign
equation. Both general linear groups have the supplied central split
torus and parabolic dynamics data of the simple trace formula. Local
Haar measures are prescribed at infinity and use the standard
integral normalizations at every finite place.

The result gives a finite base level containing the prescribed base
places and the projections of the prescribed upper places. The
character and extension are unramified outside this level, where the
finite spherical test matching and Satake evaluation hold. A single
positive scalar `c` works for `CyclicInductionLevelTests` at all
larger levels, each including every infinite place. For those tests
the upper simple cuspidal trace equals the lower simple cuspidal
trace twisted by the determinant multiplier, times `(l + 1) * c`.
The regularity, support and cuspidality conditions on those tests
are the ones in `CyclicInductionLevelTests`.

## Proof and provenance

Start with the finite exceptional set for
`cyclicInductionSphericalUnitMatching` and enlarge it using
`cyclicInductionCofiniteSphericalMatching`. Unit matching for all
integral-normalized Haar measures gives the padding premise of
`cyclicInductionUniformTraceComparison`. At each place the
adelic determinant weight restricts to the local component used
in the transfer factor. The quotient multiplier acts by the
descended character, and the factors have product one at regular
rational points. At infinity the factors are invariant under
squares of lower scalar units. These supply the remaining
premises of the uniform comparison.

This combines the simple trace comparison in Henniart–Herb,
*Automorphic Induction for GL(n)* (1995), §7.7, with the
unramified spherical matching of §7.8. The uniformity in the
finite level uses the matching unit functions at added places.
