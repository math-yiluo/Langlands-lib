# Spherical variation of matched finite adelic tests

`cyclicMatchedFiniteSphericalVariation` extends a level of matched finite
tests by prescribed pure spherical arrays at unramified base places. The
lower test at an added place is the product of the Satake transfers of the
chosen tests in the actual completions above it. Normalized Haar measures
are those of the original finite test system.

The proof keeps each old factor and uses
`localUnramifiedSphericalTests` at each added place, assuming the field
fundamental lemma. The two auxiliary cuspidal factors and the common
elliptic place are retained, so their support conditions continue to hold.
This permits the Hecke variation in a trace comparison with fixed
archimedean factors and fixed tests at the exceptional finite places.
