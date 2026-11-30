# The elliptic twisted trace identity from spherical trace comparisons

`CyclicBaseChangeEllipticTraceIdentityStatement`
(`Langlands/TraceFormula/CyclicBaseChangeEllipticTraceIdentityStatement.lean`) is the elliptic
twisted trace identity at a place `v` with a single place `w` above it, for a cuspidal weak base
change `T` over a cyclic extension `E/F` of prime degree of a cuspidal representation `S` with
unitary central character, with supercuspidal components of `T` at `w` and at a second such
place. This module reduces it to three inputs.

## The comparison producer

`CyclicBaseChangeSphericalComparisonProducerStatement.{u, uV, uW, uI, uJ}` says: for every datum
of the identity with both number fields `F` and `E` in the universe `u` (the hypotheses of
`CyclicBaseChangeEllipticTraceIdentityStatement`: `E/F` unramified at the infinite places, compact
adele quotients, a generator `σ` of prime degree `l` with `IsCyclicAlgebra σ l`, finite places
`v ≠ v'` of `F` each with exactly one place `w`, `w'` above it, cuspidal realizations `S` over `F`
and `T` over `E` with presentations `D` and `P` in the factor universes `uV` and `uW`, a unitary
central character of `S`, supercuspidal components of `P` at `w` and `w'`, `T` a weak base change
of `S`, and an irreducible admissible component of `D` at `v`), the spherical trace comparison
`CyclicBaseChangeSphericalComparisonAt hσ P w`
(`Langlands/TraceFormula/CyclicBaseChangeFixedHaarOfSphericalComparison.lean`) holds at `v` for the
elliptic norm test pairs. The universes `uI`, `uJ` are those of the index types of the comparison.

## The reduction

`cyclicBaseChangeEllipticTraceIdentity_of_sphericalComparison`: the cyclic cuspidal fibre
statement `CyclicCuspidalFiberStatement.{u, u, uV, uV}`, elliptic nonvanishing for twisted
supercuspidal characters `TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u}` and
`CyclicBaseChangeSphericalComparisonProducerStatement.{u, uV, uW, uI, uJ}` imply
`CyclicBaseChangeEllipticTraceIdentityStatement.{u, uE, uV, uW}`, with the extension in an
arbitrary universe `uE`.

Proof. `cyclicBaseChangeEllipticTraceIdentity_of_sameUniverse`
(`Langlands/TraceFormula/CyclicBaseChangeEllipticTraceIdentityUniverse.lean`) reduces the identity
to the case of both fields in the universe `u`, and
`cyclicBaseChangeEllipticTraceIdentity_iff_withConclusion` states it there with the local
conclusion `CyclicBaseChangeEllipticConclusion σ l v w P D`. For a datum, the producer gives the
spherical comparison, and `CyclicBaseChangeEllipticConclusion.of_sphericalComparison` gives the
conclusion from it with the fibre statement, the nonvanishing statement, the supercuspidal
component at `w`, the uniqueness of `w`, the weak base change and the component of `D` at `v`.
