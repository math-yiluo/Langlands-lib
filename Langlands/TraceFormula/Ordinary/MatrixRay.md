# Finite matrices along a chamber ray

`MatrixRay p A` means that each entry of the matrix \(A_x(t)\) has a
`RayControl` with parameter \(p(x)\). This is an auxiliary condition for
finite matrices representing intertwining operators as in Arthur,
*A stable trace formula I. General expansions*, §3, pp. 47–48. The
index sets are fixed as \(x\) varies. Radii and polynomial bounds may
depend on the entry.

`freeze` keeps the value at \(t=0\) for all \(t\). Measurability follows
from agreement of the real germ at zero with the measurable representative.
`mul` uses finite scalar sums and products, and `list_prod` applies it
in the order of the list. The permutation expansion proves `det` by
finite sums and products. Each adjugate entry is the determinant after
replacing a row by a fixed coordinate row.

For square matrices `inv` assumes that \(\det A_x(0)\) never vanishes and
that its reciprocal is polynomially bounded in \(p(x)\). It applies
`RayControl.inv` to the determinant and multiplies by the adjugate.
If every \(A_x(0)\) is unitary, its determinant has norm one, giving
both hypotheses. This proves `inv_unitary`. Freezing this inverse and
multiplying by the original matrix then controls
\(A_x(0)^{-1} A_x(t)\) in `ratio`.
