# Common parameters for two smooth affine groups

Let \(K\) be a complete nontrivially normed field and \(E\) a nonzero
commutative \(K\)-algebra. Identify the \(K\)-points of two smooth affine
groups with subgroups \(S,T\) by topological group isomorphisms \(f,g\).
`Realizes f M ρ` asks that the ambient matrix map \(M\) preserve the unit
and multiplication and that its restriction along \(f\) give the matrices
of \(\rho\) on \(K\)-points.

`exists_common_regular` starts with an \(E\)-linear equivalence \(e\)
between the two Lie kernels over \(E\). It chooses a dimension, two
parameter maps into \(S,T\) and a comparison matrix over \(E\). These work
simultaneously for every pair of realized representations whose
differentials correspond under \(e\) up to conjugation and whose second
trace pairing is nondegenerate over \(K\).

This is a consequence of the regular parameter construction and the trace
Gram identity. The ranks agree after extending the two parameter bases to
\(E\). The matrix \(Q\) expressing the image under \(e\) of the first basis
in the second is invertible by change of basis. `Realizes.common` forms
the charts and uses `relatedBy_chartOf` to compare their tangent matrices.
The second Gram determinant is nonzero by `tangentTrace_det_iff`. The
image of the first determinant in \(E\) is the product of \(\det(Q)^2\)
with the image of the second. Both factors are units, so the first
determinant is nonzero as well. The resulting `HasCommonCharts` uses
the same parameters and matrix independently of the representations.
