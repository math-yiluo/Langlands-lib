# Bounded eigenrows in the residual spectrum

For a representation of the adelic group, a level $U$, and a bound $L$,
`boundedRowsOn` takes the algebraic sum of the intersections of a given
subspace $S$ with each discrete level eigenblock of eigenvalue $s$ with
$|s|\le L$. Intersecting before summing makes it enough to test individual
eigenvectors in $S$, even for a subspace with no invariance assumption.
The whole space gives `boundedRows` of `ProfileWindow`.

For an isometric action, `boundedRowsOn_finite` deduces finite dimension
from finiteness of every orthonormal family of such eigenvectors. Choose
a maximal orthonormal set in each intersection. Distinct eigenblocks are
orthogonal by `discreteEigenblock_orthogonal`, so the combined family is
orthonormal and hence finite by hypothesis. Each individual set now has
finite-dimensional span, hence admits orthogonal projection onto that span.
Maximality says the orthogonal complement in its intersection is zero.
Thus the combined family spans the sum. A bound `EigenrowBoundOn` suffices
because an infinite orthonormal family would have finite subfamilies of
arbitrarily large cardinality.

If $S$ is complete, invariant and contained in the discrete part,
`boundedRows_split` splits the sum into the two sums on $S$ and $S^\perp$.
The projection commutes with the action, preserving level and the smooth
eigenrow equation, and its values belong to the discrete part. Subtraction
gives the complementary row in the same eigenblock.

For the canonical right action, take $S$ to be the cuspidal subspace.
`mainTerm.FiniteResidualRows` asks for finite dimension on $S^\perp$ for
every compact open level and every $L\ge 1$ in the frame projected to the
norm-one tangent space. `ResidualCount` of `SplitEigenrowCount` implies
this condition. On the cuspidal side `exists_cuspidalEigenrowBound` gives
the needed bound for an adapted frame. Combining both sides with the
separation theorem `TraceTerm.finiteProfiles_of_boundedRows` yields
`mainTerm.finiteProfiles_of_residual` under the radius Casimir hypothesis.
The residual finiteness condition remains an assumption in this implication.
