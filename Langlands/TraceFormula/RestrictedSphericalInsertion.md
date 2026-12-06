# Finite spherical insertions in restricted spectral tests

Fix a finite level \(s\) and a finite set \(t\) in its complement.
`restrictedSphericalLevel` is their union, viewed as a set of finite places.
`restrictedSphericalFiniteTests` assigns the specified fixed tests at \(s\)
and the inserted spherical tests at \(t\).

`RestrictedSphericalInsertionStatement` compares two finite products of
local traces in this setup. One product pads the tests on \(s\cup t\) by
integral indicators at an additional set \(e\). The other starts from the
total family `paddedSphericalTests` and takes its product over
\(s\cup e\cup t\). On the enlarged test level the two families agree by
definition. At a place outside the level both tests are the integral
indicator. The proof uses this pointwise equality and the conversion
between a product over a finite subtype and a product over its finite
set. This gives the product used in `PaddedSphericalTraceWeights`.
