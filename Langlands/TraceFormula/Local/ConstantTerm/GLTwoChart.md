# Triangular factorization and Iwasawa coordinates

`chart_of_column` reduces existence of the split GL₂ chart in `GLTwoStatement`
to a property of a compact subgroup \(K\). For each row \((x,y)\) there must
be a matrix in \(K\) whose first column pairs to zero with that row.

The invertible upper triangular matrices form a closed subset, as detected by
the lower left entry. Multiplication of a diagonal matrix by an upper unipotent
matrix parametrizes this subset homeomorphically. The determinant condition
makes both diagonal entries nonzero, and the upper unipotent coordinate is the
upper right entry divided by the first diagonal entry. These formulas give a
continuous inverse. Conjugation normalizes the radical by the calculation in
`GLTwoCoordinates`.

Apply the column property to the bottom row of an arbitrary invertible matrix
\(g\). Then \(gk\) is upper triangular, so factoring it and multiplying by
\(k^{-1}\) gives the required decomposition. `glTwo_of_column` combines this
construction for nondiscrete fields with the coordinate calculations for every
chart having the specified embedding and radical.
