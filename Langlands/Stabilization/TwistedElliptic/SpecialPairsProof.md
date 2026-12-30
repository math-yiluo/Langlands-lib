# Functoriality for comparisons of special points

`specialPairs` proves `SpecialPairsStatement` by combining the five
assertions of `SpecialPairsSteps`. An identification by \(y\) acts on the
ambient geometric group by \(g\mapsto y^{-1}gy\). The comparison attached
to it is a topological group isomorphism on the degree-zero relative
adelic class groups.

For existence the proof first applies `innerCanonicalReduction`.
`innerAlignment` aligns the tori by conjugation from the stable cover.
`innerCorrection` and `TorusResolution.inducedTransport` supply a
correction and the resulting cochain transport. `innerHomotopy` makes
the map on classes independent of these choices.
`TorusResolution.inducedBijective` and `innerContinuity` give bijectivity,
continuity and openness, hence a continuous inverse.

`specialPairsFunctoriality` uses the special center to compose and
reverse point identifications. The canonical inner comparison gives a
comparison for every identification. Composition of corrected alignments
then shows that transporting first by \(y\) and then by \(z\) gives a
canonical comparison for \(yz\). `specialElliptic` transports split
components in both directions, which proves equivalence of ellipticity.

There are two compatibility requirements. The inner abelianization laws
identify the images in the two class groups for the same adelic point.
For related cosets, the geometric comparison of
factorizations gives transfer of both defects by
`specialFactorGeometryReduction`. Together with descent of the special
space, `specialRelatedReduction` identifies the resulting cohomology
classes. `specialCompatibilityReduction` combines these two assertions.

Finally `specialPairsReduction` applies `TorusResolution.canonical_unique`.
For the unit identification the comparison equals its own square by
composition and uniqueness. Its injectivity forces it to be the identity.
Composing the comparisons for \(y\) and \(y^{-1}\) now gives this identity,
so the comparison for the inverse identification is the inverse map.
