# Measures for the extended set of conorms

`CorrectedMeasuresStatement` isolates the normalization conditions in
`CorrectedEllipticStabilizationStatement` that enter the construction of
`Corrected.Unitary.Realization`. Fix a connected reductive group over a
number field, a split regular twist, a twisted inner form and a character.
For any frame and system with `Corrected.Indexing`, the statement asks for
one family of `Corrected.Measures` over the whole system. These data include
the split conorm, normalized Haar measures and normalized orbital data at
both kinds of conorm.

For all rational and stable source measures and every such family, the
coefficient and the split measure ratio at each endoscopic datum must be
positive. So must the index of each relevant or additional stable class.
The index is the cardinality in `EllipticEndoscopy.classIndex`, so positivity
requires both finiteness and nonemptiness. This part of the formula can be
stated before choosing the source and target tests. It assumes the indexing
and does not assert a comparison of orbital integrals.
