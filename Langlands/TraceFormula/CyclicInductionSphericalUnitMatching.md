# Matching integral unit tests in cyclic automorphic induction

The extension `L/K` is cyclic Galois of prime degree `l + 1`, with
both number fields in the same universe. The upper rank is `m + 1`
and the lower rank is `(m + 1) * (l + 1)`. The hypotheses are the
cyclic induction fundamental lemma, a unitary norm-kernel Hecke
character, a basis for restriction of scalars, and a nonzero
transfer-factor scalar satisfying the sign equation.

`CyclicInductionSphericalUnitMatchingStatement` supplies a finite
base level containing any prescribed base places and the projections
of any prescribed upper places. At each finite place outside that
level, the characteristic functions of the lower and upper integral
matrix subgroups match for the adelic determinant weight and cyclic
induction transfer factor. Here the upper subgroup is formed over the
integral order in the completed tensor algebra. The statement permits
any Haar measures assigning mass one to the two subgroups.

## Proof and provenance

At a split place the chart identifies the upper group with the block
Levi. The place labels and completion maps identify the preimage of
the integral Levi with the upper integral group. Thus the pushforward
of the product-normalized upper measure is the normalized Levi
measure. The normalized ordinary constant term of the lower unit
is the indicator of the integral Levi by `sphericalUnitConstantTerm`.
Pulling back gives the upper unit, and
`cyclicInductionSplitConstantTermMatching` gives matching. The local
determinant weight is trivial by the norm kernel identity for a
degree-one completion.

At an inert place the spherical algebra homomorphism in
`cyclicInductionInertSphericalTensorMatching` sends the identity to
the identity. The upper unit is then the indicator of integral
matrices in the completed tensor coordinates. In each case uniqueness
of Haar measure with a prescribed mass gives the conclusion for all
the specified measures. The finite level combines
`cyclicInductionFiniteLevel` and `cyclicInductionIntegralBasis`.

The unit identities are the split and inert cases of the
unramified matching argument in Henniart–Herb, *Automorphic
Induction for GL(n)* (1995), §7.8, pp. 169–171. They give matching
tests at the additional places when comparing two finite levels.
