# Level-compatible local measures for global spectral labels

This module supplies the measure comparison for the restrictions of global
spectral terms to the tests $f\times u^V$ in Arthur, *A stable trace formula I*,
§1, p. 14 and §3, pp. 48–49. It works at a Levi $N$ with the Haar measure
of the corresponding discrete component. It assumes the global height domain
at $N$ is closed, as supplied by `CentralFibre.closed_domain_map` in the
case of a central image from a connected reductive group.

## A Borel quotient for the component

The central kernel measure in a discrete component is finite on compacts
and right invariant. Take a compactly supported continuous real function
whose integral against the component Haar measure is nonzero. The Weil
formula for the supplied quotient writes that integral in terms of orbital
averages. If the central measure vanished, all the averages would vanish.
Thus the central measure is nonzero. Centrality makes it left invariant,
and regularity on the closed, second countable locally compact kernel gives
positivity on open sets. This proves `DiscreteComponent.dz_haar`.

The global component Haar is a scalar multiple of the standard norm-one
Haar, hence right invariant by norm-one unimodularity. The Weil existence
theorem now supplies a compatible measure with the Borel structure on the
quotient by the central kernel (`exists_borel_quotient`). This construction
allows the original component quotient to have an unspecified measurable
structure.

## Choosing the local measures

`GlobalLabels.exists_normalized` uses the equality of central data at $N$,
the connected reductivity in the induction data and `Level.exists_atLevel`.
It gives a Borel global quotient measure and local measures whose Borel
quotient is the projection of its restriction to the outside level.
`normalizedMeasures` chooses the local measures satisfying this property.
The predicate defining the choice depends on the spectral labels only
through the component Haar measure. Equality of that measure therefore
gives equality of the choices even across radii and inducing families at
the same level (`normalizedMeasures_congr`). For spectral operators using
these chosen measures at $N$, `levelMeasures` proves the measure condition
of `SectionFamily` used in the diagonal and proper branch computations.
