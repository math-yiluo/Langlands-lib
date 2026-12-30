# Test isomorphisms for conjugation of special points

The construction in `RationalGeometricMaps` describes an ambient isomorphism as an inner automorphism composed with a chart. To specialize it to conjugation on the quasi-split group, `identityForm` uses the identity isomorphism with origin and cochains equal to one. `alignment_eq` identifies the two descriptions on geometric points. `geometric_maps` then uses the inner comparison attached to an identification of special points to obtain the subgroup and cover isomorphisms.

`test_conj` evaluates the identity chart on a test by projecting the defining pullback lift. Its transport by $f$ therefore acts by ordinary conjugation by the pullback of $f$. Finally `wide_diagonal_iff` applies preservation of diagonal points to the isomorphism and to its inverse.
