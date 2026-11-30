# Vanishing of a Weil twisted trace from a tempered local test

`weilTwistedTrace_eq_zero_of_tempered` applies to the quotient representation of the
Weil restriction of `GL_{r+1}` for a number field extension `L/K`. The test factors
at a finite place whose local base change algebra is identified with the local
field `E` and whose Galois action corresponds to `σ`. Assume that the test
operator is trace class with cuspidal range and that its factor on `GL_{r+1}(E)`
annihilates all irreducible tempered twisted traces. The global operator composed
with the Galois twisting operator has zero trace.

`weilFinitePlaceGroupEquiv` composes the matrix coordinates of the actual local
Weil points with the given coefficient isomorphism. The identities for local
projections and insertion at a single place show that the adelic twist restricts
to the transport of the entrywise action of `σ`. Pullback of the local
representation preserves admissibility and irreducibility, and the transported
covariance gives a `SigmaIntertwiner`. `twistedDistribution_comp_equiv` changes
variables with the pushforward Haar measure. The vanishing for this irreducible
admissible local representation follows from `twistedDistribution_eq_zero_of_tempered`.

`weilCuspidalSpectralTransport` supplies compactness of the cuspidal integrated
operators. The quotient twist satisfies
`IsotypicTrace.twistOperator_quotientL2RightTranslate`, so
`cuspidalTwistedTrace_eq_zero_of_local` applies with the transported local test on
the actual local group.

This is the spectral step of the globalization argument in Arthur–Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, proof of Proposition 2.7, printed pp. 16–17.
