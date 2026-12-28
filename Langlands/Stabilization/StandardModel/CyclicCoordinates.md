# Torus coordinates for a free eigenvalue group

`Chart` specifies a point of a complex torus whose character values
are distinct and include every element of the given subgroup of
complex units. For a finitely generated torsion-free subgroup, take
the coordinates of `ExponentialPolynomials.integral_basis`. The
inclusion of the subgroup into the complex units defines a character
of this integer lattice. `TorusLattice.evaluate_surjective` gives
the point, and bijectivity of the basis coordinates proves the two
assertions about character values.
