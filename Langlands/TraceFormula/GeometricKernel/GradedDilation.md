# Detecting weighted homogeneity by a single dilation

For weights $d_i$ on the coordinates, `dilate` multiplies coordinate
$i$ by $2^{d_i}$. Over a field of characteristic zero, a natural map of
coordinate spaces that commutes with this single dilation is a family
of weighted homogeneous polynomials. This internal criterion turns
pointwise symmetries of operations on unipotent groups into polynomial
data for `GradedPolynomial`.

`DilationMap` takes values in coordinate vectors over every commutative
algebra in the same universe as the field. Naturality with respect to
evaluation from the polynomial ring shows that the map is given by its
value `poly` on the variables (`aeval_poly`).

`coeff_dilate` first computes the substitution of the scaled variables
in a monomial of multidegree $m$. The coefficient acquires the factor
$2^{\sum_i m_i d_i}$. Additivity extends this computation to polynomials.
For a component scaling by $2^r$, cancellation at each nonzero
coefficient and injectivity of the natural numbers in the field yield
$\sum_i m_i d_i=r$. This proves `isWeightedHomogeneous_of_dilate`.
For positive weights `DilationMap.graded` packages the resulting
polynomials, and `graded_apply` identifies their evaluations with the
given map on every algebra.
