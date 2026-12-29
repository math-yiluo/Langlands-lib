# Existence, uniqueness and translation invariance of orbital signs

`OrbitalSignExistenceStatement` is obtained from `OrbitalSignStatement` by
retaining all its hypotheses and removing the single conjunct
`HasSign θ (adelicPoint p) 1`. It separates finite support and invariance of
the product of local signs from the global reciprocity law.

For a connected reductive group over a number field and a quasi-semisimple
rational point of the twist, there is a unique sign on the diagonal and at
every adelic endpoint of a stable coset. The value at such an endpoint is
unchanged on passing to an endpoint of a right translate of the coset.
`OrbitalSign.HasSign` includes finiteness of the set of finite places where
the local factor differs from one. Existence therefore asserts that the
product defining this value is supported at finitely many places. No value
for the product on the diagonal is specified.

This is an internal subdivision of the sign assertion in `OrbitalSign`.
The finiteness part can use the almost-everywhere quasi-splitness of the
rational neutral twisted centralizer and its local comparisons in
`AdelicEndpointLocalStatement`.
