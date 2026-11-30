# The elliptic twisted trace identity from spherical comparisons on the split centre

`CyclicBaseChangeEllipticTraceIdentityStatement`
(`Langlands/TraceFormula/CyclicBaseChangeEllipticTraceIdentityStatement.lean`) is the elliptic
twisted trace identity at a place `v` with a single place `w` above it, for a cuspidal weak base
change `T` over a cyclic extension `E/F` of prime degree of a cuspidal representation `S` with
unitary central character, with supercuspidal components of `T` at `w` and at a second such
place. This module reduces it to three inputs, of which the spherical comparison is needed
only for realizations trivial on their positive split centres `A_G`.

The comparison of the trace formulas is made on the cuspidal spectrum of `A_G \ G(𝔸)`, which
contains the realizations trivial on `A_G`; a cuspidal realization with a unitary central
character need not be. Compatible twists by `|det|^s` and by its norm pullback move a weak base
change pair to this case (`CuspidalOperatorRealization.weakBaseChangeSplitCentre`,
`Langlands/Automorphic/Unramified/WeakBaseChangeSplitCentre.lean`), and the local elliptic
identity passes back through the twists.

## The comparison producer

`CyclicBaseChangeSplitCentreComparisonProducerStatement.{u, uV, uW, uI, uJ}` says: for every
datum with both number fields `F` and `E` in the universe `u` (`E/F` unramified at the infinite
places, compact adele quotients, a generator `σ` of prime degree `l` with
`IsCyclicAlgebra σ l`, finite places `v ≠ v'` of `F` each with exactly one place `w`, `w'` of `E`
above it, cuspidal realizations `S` over `F` and `T` over `E` with presentations `D` and `P` in
the factor universes `uV` and `uW`, both `S` and `T` trivial on their positive split centres
(`CuspidalPairPoles.IsTrivialOnSplitCentre`), supercuspidal components of `P` at `w` and `w'`,
`T` a weak base change of `S`, and an irreducible admissible component of `D` at `v`), the
spherical trace comparison `CyclicBaseChangeSphericalComparisonAt hσ P w`
(`Langlands/TraceFormula/CyclicBaseChangeFixedHaarOfSphericalComparison.lean`) holds at `v` for
the elliptic norm test pairs. The universes `uI`, `uJ` are those of the index types of the
comparison.

It differs from `CyclicBaseChangeSphericalComparisonProducerStatement`
(`Langlands/TraceFormula/CyclicBaseChangeEllipticTraceIdentityOfSphericalComparison.lean`) only
in the hypotheses on the central characters: the triviality of `S` and `T` on their split
centres replaces the unitarity of the central character of `S`.

## The reduction

`cyclicBaseChangeEllipticTraceIdentity_of_splitCentreComparison`: the cyclic cuspidal fibre
statement `CyclicCuspidalFiberStatement.{u, u, uV, uV}`, elliptic nonvanishing for twisted
supercuspidal characters `TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u}` and
`CyclicBaseChangeSplitCentreComparisonProducerStatement.{u, uV, uW, uI, uJ}` imply
`CyclicBaseChangeEllipticTraceIdentityStatement.{u, uE, uV, uW}`, with the extension in an
arbitrary universe `uE`.

Proof. `cyclicBaseChangeEllipticTraceIdentity_of_sameUniverse`
(`Langlands/TraceFormula/CyclicBaseChangeEllipticTraceIdentityUniverse.lean`) reduces the identity
to the case of both fields in the universe `u`, and `cyclicBaseChangeEllipticTraceIdentity_of_splitCentre`
(`Langlands/TraceFormula/CyclicBaseChangeEllipticTraceIdentitySplitCentre.lean`) reduces that case
to `CyclicBaseChangeEllipticTraceIdentityOnSplitCentre`, the local conclusion
`CyclicBaseChangeEllipticConclusion σ l v w P D` for every datum with `S` and `T` trivial on their
split centres. For such a datum, the producer gives the spherical comparison, and
`CyclicBaseChangeEllipticConclusion.of_sphericalComparison` gives the conclusion from it with the
fibre statement, the nonvanishing statement, the supercuspidal component at `w`, the uniqueness
of `w`, the weak base change and the component of `D` at `v`.
