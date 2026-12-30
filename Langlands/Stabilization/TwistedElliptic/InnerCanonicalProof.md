# Canonical inner comparison of relative adelic classes

`innerCanonical` specializes `innerCanonicalReduction` to the comparison
theorems for an inner isomorphism of pairs. For the given resolutions
choose an alignment by `innerAlignment` and then a Galois correction
by `innerCorrection`.
The theorem `TorusResolution.inducedTransport` produces a transport on
the three-term complexes of adelic classes.

Its map on degree zero is bijective by `TorusResolution.inducedBijective`
and continuous and open by `innerContinuity`. This gives the required
topological group isomorphism. For any other alignment and correction
the same existence theorems give a transport, and `innerHomotopy`
compares every such transport with the first one. Since a homotopy
implies equality on degree zero, all choices give the same map. This
is the agreement required by `TorusResolution.Canonical`.
