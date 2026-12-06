# Cuspidal local tests with a common orbit trace

`CyclicInductionCuspidalPlaceTestsStatement` applies the matching cusp form
premise at the unique place above a finite place of the cyclic extension.
The specified norm character, basis, sign eigenvector and Haar measures are
used for the matching. Both tests have vanishing constant terms, and the
upper test has a common nonzero trace in the presented irreducible admissible
components of the Galois conjugates.

The global generator gives a local generator of the same degree by
`isCyclicAlgebra_uniquePlace`. The non-isomorphic supercuspidal conjugates
give trivial local stabilizer by
`hasTrivialGaloisStabilizer_of_distinct_conjugates`. The matching premise then
supplies the tests and the traces of the local pullbacks. Arithmetic transport
identifies the component of the inverse arithmetic conjugate with the
corresponding positive power of the local pullback, and equivalence preserves
its distribution. This is the choice at the supercuspidal place in the
Henniart–Herb trace comparison.
