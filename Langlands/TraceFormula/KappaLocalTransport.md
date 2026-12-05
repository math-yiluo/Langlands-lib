# Transport of character-weighted local integrals and traces

`weightedLocalOrbitalNonvanishingAt_of_matrixEquiv` transports the matrix
orbital data along a continuous group isomorphism to finite-place group-scheme
points. For a regular semisimple matrix the compatible measures exist by
`orbitalMeasureExistence`. Nonvanishing of the `κ`-orbital integral forces
triviality of the character on the centralizer. The pushforwards of the centralizer
and quotient measures are compatible, and `WeightedOrbitalEquiv` identifies
the weighted integrals.

`kappaTwistedDistribution_eq_zero_of_transport` composes a local representation
with the group isomorphism and uses `universeLiftRepresentation` to move it to
the carrier universe of the given vanishing hypothesis. Admissibility and
irreducibility are preserved. Character transport turns the inverse-weight
covariance equation into `IsKappaIntertwiner` for the conjugated operator.
The distribution formulas for equivalent representations and transported Haar
measures give the asserted vanishing for the pulled-back test.
