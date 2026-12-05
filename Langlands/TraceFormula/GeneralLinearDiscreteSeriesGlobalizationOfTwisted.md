# Ordinary discrete-series globalization from twisted globalization

`generalLinearDiscreteSeriesGlobalizationOfTwisted` proves
`GeneralLinearDiscreteSeriesGlobalizationStatement` at its three independent universes.
It specializes `sigmaDiscreteTwistedGlobalization` to the identity extension of the
given number field. Every place splits into one factor. The infinitude of finite
places supplies the extra auxiliary place required by the twisted theorem.

The right tensor unit identifies the local tensor algebra with the prescribed
completion and carries the identity local automorphism to the identity. Ordinary
square-integrability gives the σ-discrete series condition for this automorphism
by `isSigmaDiscreteSeries_one_of_isSquareIntegrable`. Its transport under
`IsSigmaDiscreteSeries.comp_generalLinearRingEquiv` supplies the input to
twisted globalization. The completion map at the place above itself is the
identity by density of the number field. Thus the comparison with the
globalized action descends along the entrywise tensor isomorphism to a comparison
of the actual representations of the completed group.

`cuspidalAllLocalIrreduciblePresentationExistence` and `exists_small` give a
presentation of the same cuspidal realization with irreducible admissible
components at every finite place in the requested carrier universe.
At the prescribed place, the comparison with the given irreducible action
implies irreducibility of the first presentation's component. The equivalence
of irreducible components of two presentations carries this comparison to the
resized presentation and preserves supercuspidality at both auxiliary places.
The trivial character supplies the unitary unramified twist.

This is the degree-one case of the twisted globalization of
Henniart–Lemaire (2011), II.6.16. The proof uses the corresponding Library theorem
with the trivial cyclic extension and its own presentation comparison.
