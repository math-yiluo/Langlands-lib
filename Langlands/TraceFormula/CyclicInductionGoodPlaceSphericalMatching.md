# Spherical tests for the finite-level cyclic induction comparison

The extension `L/K` is cyclic Galois of prime degree `l + 1`, with
both number fields in the same universe. The upper rank is `m + 1`
and the lower rank is `(m + 1) * (l + 1)`. The results take the cyclic
induction fundamental lemma, a unitary norm-kernel Hecke character, a
basis of `L` over `K`, and a nonzero transfer-factor scalar satisfying
the sign equation.

`HasCyclicInductionSphericalMatchingAt` is the testing property at a
finite place. For each lower spherical test `φ`, it gives a finitely
supported complex family indexed by tuples of spherical tests on the
actual upper completions. The sum of products in the completed tensor
coordinates matches `φ` for the cyclic induction determinant weight,
transfer factor and normalized measures. Evaluate the same combination
by multiplying the upper Satake character values on each tuple and
summing with the supplied coefficients. The result is the lower
character value on `φ` if the lower Euler denominator equals the product
of the upper Euler denominators with variables raised to their
respective inertia degrees.

`CyclicInductionGoodPlaceSphericalMatchingStatement` proves this
property at a place with residue characteristic greater than the lower
rank and ramification index one above it. The scalar and its inverse
must be integral at the upper places. When there is one upper place,
integrality must also be detected by the completed basis coordinates.
`CyclicInductionCofiniteSphericalMatchingStatement` finds a finite base
level containing any prescribed base places and the projections of any
prescribed upper places. The character is unramified and all
ramification indices are one outside this level, where the testing
property holds.

## Proof and provenance

`cyclicInductionLocalAlgebras` gives a cyclically split tensor or a
single upper completion. In the split case the local norm group is
the whole multiplicative group, so the determinant weight is trivial.
`cyclicInductionSplitSphericalInsertion` provides the finite family,
whose sum of single entries in the finitely supported space adds the
coefficients when a tuple repeats. In the inert case
`cyclicInductionInertSphericalTensorMatching` provides the single test
at the only upper completion. The formula for the local degree
identifies that completion's inertia degree with `l + 1` and gives
inertia degree one in the split case.

`cyclicInductionFiniteLevel` excludes ramification, small residue
characteristics and failures of scalar integrality. Enlarge the level
by the finite exceptional set for `cyclicInductionIntegralBasis` to
apply the placewise proof. The two spherical operations are the
completely split and inert cases of Henniart–Herb, *Automorphic
Induction for GL(n)* (1995), §7.8, pp. 169–171. The finite-level
statement combines their tensor-coordinate realizations with the
unramified Euler denominator convention in `SpectralSystem.inducedEulerPolynomial`.
