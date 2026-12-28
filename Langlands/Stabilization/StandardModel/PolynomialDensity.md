# Nonvanishing on a connected matrix subgroup

`PolynomialDensity.dense_eval` proves that if a polynomial in matrix
and inverse entries is nonzero somewhere on a connected matrix
subgroup, its nonvanishing locus is dense there. It is an auxiliary
fact about the complex topology for the study of neutral components.

Matrix multiplication and inversion express $f(xy)$ as a finite sum
of products $a_i(x)b_i(y)$, first for coordinate functions and then
for all polynomials. Consequently the translates of $f$ belong to a
fixed finite-dimensional space $W$. The subspace of elements of $W$
vanishing near the identity has finitely many generators. All of
them vanish on one common neighbourhood, so the entire subspace
vanishes there.

Let $U$ be the interior of the zero set of $f$. For each $y\in U$
the translate $z\mapsto f(yz)$ belongs to this subspace. If $x$ is
in the closure of $U$, choose $y\in U$ close enough that $y^{-1}x$
lies in the common open neighbourhood. Then $f$ vanishes near $x$.
Thus $U$ is both open and closed. Connectedness and the nonzero
value force $U$ to be empty.
