# Transport of nonzero local twisted orbital integrals

`localTwistedOrbitalNonvanishingAt_of_equiv` starts with a topological group
isomorphism from a finite-place group to a model group and assumes it commutes
with their twists. Compatible ambient, centralizer and quotient measures on
the model group for a nonzero orbital integral give compatible measures for
a nonzero orbital integral of the pulled-back test.

The proof uses the inverse isomorphism on the groups, its restriction
`twistedCentralizerEquiv` to the twisted centralizers, and
`twistedOrbitQuotientEquiv` on the left coset spaces. The measure pushforward
identities are `isCompatible_map_twistedOrbit` and
`integrable_and_twistedOrbitalIntegral_map_equiv`. Transport of Haar and
right-invariance gives the measure conditions of
`LocalTwistedOrbitalNonvanishingAt`.

This is the change of local coordinates in the global test argument of
Arthur–Clozel (1989), Chapter 1, proof of Proposition 2.7, printed pp. 16–17.
