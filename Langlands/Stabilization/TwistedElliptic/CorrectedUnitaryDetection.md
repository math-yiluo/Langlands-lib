# Signed detection in arbitrarily small neighbourhoods of the unitary identity

`CorrectedUnitaryDetectionStatement` isolates the source integral in
`CorrectedUnitaryNonvanishingStatement`. Given any `UnitaryOrbit.Chart`,
the statement asks for existence of stable measures and, inside any given
adelic neighbourhood of the identity, a `Trial` whose open set is contained
in that neighbourhood. Thus the test vanishes outside the neighbourhood
and at all special endpoints. The trial includes the full system of
rational representatives containing the identity. `Trial.Detected` retains
the positivity and summability requirements on this system.

`Trial.Signed` requires the **same** test to give a nonzero signed stable
coset integral at the rational identity both before and after the average
over the fixed positive centre. The orbital character is trivial. The
quantifiers include every stable measure system and every torus resolution
at the identity. This strengthens the two source conditions `raw` and
`averaged` of `Realization` for use before the endoscopic indices are chosen.

The integral is the one of Labesse, *Stable twisted trace formula: elliptic
terms* (2004), V.2, p. 524, including the sign at the endpoint as in
`Kappa.orbital`. The neighbourhood assertion is internal. It is motivated
by properness of `Kappa.endpoint` and local constancy of `Kappa.sign` in
`Kappa.Geometry`, together with the isolation in `trial_exists`. It makes
no assertion of existence of a chart, endoscopic indexing or matching
functions.
