# Coordinates for an image of a complex torus

`LaurentImage.description` applies to a matrix representation whose
entries lie in the span of Laurent characters. It gives a surjective
homomorphism to a coordinate torus, together with polynomials reading
the coordinates and their inverses from the representation and
recovering the matrix entries from these coordinates.

Choose an integral basis for the submodule `weights ρ` and restrict
evaluation to it. Every homomorphism on this submodule extends to the
ambient lattice by Baer's criterion, since complex units have roots
of all nonzero integral orders. The extended homomorphism is evaluation
at a point, proving surjectivity. Reading a coordinate uses the defining
property of a basis weight. Inversion gives its reciprocal. Conversely
`LaurentImage.span` expresses each entry in the span of these lattice
characters. Positive and negative exponents give polynomials in the
coordinates and their reciprocals.
