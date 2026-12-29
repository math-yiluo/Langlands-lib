# Comparing two regular parameter systems

For regular parameters on the \(K\)-points of an affine \(K\)-group,
`RegularParameters.basis` is the image of the standard basis under the
tangent equivalence. Suppose that the two affine groups are locally of
finite type and their Lie kernels over a nontrivial commutative
\(K\)-algebra \(E\) are identified by an \(E\)-linear equivalence \(e\).
The scalar extensions of the two parameter bases are bases of those
kernels. Comparing their ranks gives `dim_eq`.

For parameters \(c,a\) of the same dimension, `c.comparison a e` is the
matrix \(Q\) whose \(i\)-th column gives the coordinates of the transported
\(i\)-th basis vector of \(c\) in the basis of \(a\), both over \(E\).
The reverse change of basis is an inverse, so its determinant is nonzero
when \(E\) is nontrivial.

`relatedBy_chartOf` applies this comparison to matrix charts built from
the two parameter systems. Assume that a matrix \(A\) over \(E\) conjugates
the first differential to the second composed with \(e\). By
`map_tangent`, extension of a chart tangent matrix gives the differential
on the corresponding extended basis vector. Applying the second
differential to the basis expansion above proves `RelatedBy Q`. Thus only
the conjugating matrix can depend on the representations in this argument.
