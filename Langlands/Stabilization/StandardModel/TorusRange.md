# Algebraic torus structure on the image

`LaurentImage.torus_range` constructs a `TorusChart` on the range of
any homomorphism of a coordinate torus to a complex general linear
group whose entries are in the span of Laurent characters. This
provides the torus image used to compare normalizers under quotients.

The matrix and inverse matrix variables used for regular functions can
be used to test algebraicity even though `Algebraic` uses the matrix
entries alone. Polynomial induction clears denominators by powers
of the determinant, using the adjugate for the inverse. The determinant
is nonzero at all points under consideration.

Take the two families of polynomials from `LaurentImage.description`.
At any point satisfying the equations of the range, the polynomials
for each coordinate and its reciprocal have product one. Thus they
specify a torus point. Substituting these polynomials in the recovery
formulas gives the original matrix, since this identity holds on the
range. By surjectivity of the coordinate map the matrix belongs to
the range. This proves algebraicity.

Two parameters give the same matrix exactly when they give the same
coordinates, by the two sets of formulas. Choosing a lift of each
coordinate tuple thus gives a well-defined multiplicative equivalence
with the range. The same formulas provide regularity in both directions.
