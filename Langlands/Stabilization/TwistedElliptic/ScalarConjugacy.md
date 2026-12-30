# Geometric conjugacy of scalar determinant-one groups

For two nondegenerate scalar quadratic forms on the same nonempty finite
index set over a field of characteristic zero, `scalarNormOneGeometricIso`
identifies their determinant-one isometry groups over the algebraic
closure. This permits a geometric computation on a split model even when
the two forms have different Witt indices over the original field.

Write \(D,Q\) for representative matrices. Their polar matrices
\(D+D^t,Q+Q^t\) remain invertible over the closure. By Mathlib's
`QuadraticForm.equivalent_of_isAlgClosed` the quadratic forms attached to
these symmetric matrices are equivalent. The result
`gramCongruent_of_equivalent` converts this equivalence into a matrix
\(P\) satisfying

\[
 P(D+D^t)P^t=Q+Q^t.
\]

Thus \(PDP^t-Q\) is skew-symmetric and, since two is invertible, has
zero diagonal. This proves `ScalarConjugacy.exists_congruence`.

The construction `ScalarConjugacy.isoOfCongruence` works over any field
extension with such a matrix \(P\) modulo alternating matrices. On a
relative test scheme, evaluate \(P\) in its ring of global sections.
`BilinearCoordinate.algebraMap_baseChange` identifies the composite map
on coefficients. By `OrthogonalMatrix.isAlt_conj_sub_iff` conjugation
by the resulting matrix preserves the isometry equation modulo
alternating matrices in both directions. It preserves the determinant
by multiplicativity. Hence `ScalarNormOnePoints.pointsEquiv` gives a
multiplicative equivalence of the actual points. The entries of the
change of basis pull back along any map of tests. The matrix formula
therefore gives naturality, and `isoOfPoints` produces the group scheme
isomorphism. This argument makes no assertion of descent of the chosen
isomorphism to the original field.
