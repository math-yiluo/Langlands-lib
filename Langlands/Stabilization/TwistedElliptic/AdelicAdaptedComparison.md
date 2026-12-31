# Comparison of adapted tangent families

The argument works over a common extension algebra $E$ of the local field.
For the quotient, the prescribed conjugation intertwines the model maps
through a linear equivalence. Expand each transported basis vector in the
second extended basis. Naturality of `modelLie` identifies its coefficients
with the columns of `RegularParameters.comparison`.

For the source, conjugate the first family by the given lift. Centrality fixes
each of the kernel columns. They span the full kernel over $E$ by exactness
and the basis extension theorem. To apply that theorem, `kernel_expansion`
transports the torus basis to the group over the local field and back using
the natural base change identifications. Projecting the remaining columns
recovers the quotient comparison by equivariance of the differential.
`exists_kernelBlock` thus gives a comparison matrix with diagonal blocks the
identity and the quotient comparison.

Finally, the kernel differential of a representation commutes with changes
of coefficients and carries the adjoint action to matrix conjugation. Applying
it to each family yields the two `RelatedBy` relations in
`AdaptedTangents.related`.
