# Canonical comparison for a rational prenorm

`rationalTransport` proves the rational comparison in Labesse, *Stable twisted trace formula,
elliptic terms*, IV.2.1, p. 513, with the ellipticity and compatibility
conditions of `RationalTransportStatement`.

Start with the given special pair and its specified translating point
\(w\). Pulling back a preserved Borel pair gives quasi-semisimplicity of
the rational point. The same \(w\) witnesses that the special pair is a
prenorm, so `specialInner` identifies the stable centralizers, as in
III.4.9. These data suffice for `rationalElliptic` and give an inner
comparison whose geometric map is \(g \mapsto w\psi(g)w^{-1}\).

For the two given torus resolutions, `innerCanonical` gives a topological
group isomorphism. Rewriting its geometric comparison by the formula
above gives the required canonicity predicate for the stated map.
The isomorphism agrees on every class
with every induced transport. Its canonicity predicate also supplies an
alignment, a correction and an induced transport. Choose these once.
Rewrite the isomorphism on the ambient image using this agreement and
apply `rationalAmbientCompatibility`. For each enlargement, the same
agreement on the projected class of a coset lets
`rationalClassCompatibility` identify its image with the class of the
corresponding transporter point. The isomorphism is thus independent of
the enlargement.
