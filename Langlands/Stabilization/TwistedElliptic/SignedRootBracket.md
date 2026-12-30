# The sign on the sum of adjacent roots

`long_return` concerns a connected reductive group in characteristic zero with a split maximal torus. Assume an automorphism acts on the Lie root spaces by the permutation of a twist and returns identically on each root outside `long`. Its differential raised to the orbit period acts by minus one on each `long` root space.

Write such a root as a translate of the sum of two adjacent roots in a single orbit. In `adjacent_pair`, choose opposite root vectors `x,z` with bracket the coroot vector for the first root. The difference of the adjacent roots is absent, so `z` commutes with a vector `y` on the second line. If `x` also commuted with a nonzero `y`, the Jacobi identity would force the coroot vector to commute with `y`, contradicting the Cartan integer −1.

Take `y` to be the half-period translate of `x`. By the assumed return on the first line, the half-period swaps these vectors. It therefore negates their nonzero bracket, which lies on the sum line. The sum has this half-period as its period. Transporting by further powers and using one-dimensionality gives the sign on the full line of every translate.
