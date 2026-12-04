# Finite-place matching tests and local character products

At a split finite place `splitLocalTraceChart` composes the division algebra's
matrix chart with the inverse matrix chart of the general linear group. Both
charts carry their local Haar measures to the same spherical measure. The
proof uses the charts for the canonical spherical topology to verify this
measure identity and the charts for the matrix-units topology to transport
the test functions.

`divisionTestLocus` uses the inverse images of the regular units at the two
division places and the entire local group elsewhere.
`exists_matchingFiniteTests` sends the two division-place tests to their
division-unit models and applies `divisionRegularTransfer`. At the split
places it sends the tests directly through the matrix charts. Pulling back
these tests in `divisionLocalTests` recovers the starting family. The
regular-support restriction is the one used in local matching of orbital
integrals in Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales
simples p-adiques*, B.2.c 1), printed p. 83.

`matchingLocalRepresentation` pulls the two local Jacquet–Langlands partners
back to the actual division-group points at the division places. At the
split places it pulls the general linear factors back through
`splitLocalTraceChart`. Admissibility and irreducibility are preserved by each
topological group isomorphism.

`prod_distribution_eq_of_matchingTests` transports the local distributions
through the measure-preserving charts. The local matching-trace identity
contributes a factor of \((-1)^r\) at each distinguished place. The two
places are distinct and both lie in the finite product, so their signs
multiply to \(1\). At the remaining places the two distributions agree
after transporting the test function.
