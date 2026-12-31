# Comparing frames adapted to a common kernel

This module gives a criterion for the kernel block relation in
`ProjectionCharts` using the tangent bases underlying two systems of
regular parameters. `InFrame` says that after extending scalars the
tangent matrices are the values of a linear map on a given basis.

## Two representations in one frame

Suppose a linear isomorphism identifies the tangent spaces and two pairs
of matrix representations intertwine under this isomorphism, each by its
own conjugation. `InFrame.related` expands each transported basis vector
in the other basis, giving `RelatedBy` for the corresponding coordinate
matrix. If the first pair already matches on the kernel vectors and the
second side of that pair has injective differential, `InFrame.same_vector`
identifies those basis vectors themselves.

`kernelBlock_of_basis` now reads off the first columns of the basis
matrix. They are the corresponding columns of the identity. Taking the
two right submatrices therefore gives a matrix `kernelBlock L T`. The
determinant of a basis change is a unit and equals the determinant of
\(T\). `kernelBlock_of_frames` applies this same basis change to the
second representation pair. If the kernel tangents on the second side
vanish, `RelatedBy.quotient` gives the relation by \(T\) on the specified
transverse tangents.

## Regular parameter changes

`RegularParameters.frame` maps the standard basis first by the linear
change of parameters, then by the original tangent isomorphism. Expanding
an arbitrary vector in standard coordinates upgrades the formula for
`chartOf_tangent` to one for the differential. For any chart whose
differential is obtained by this parameter change, naturality of tangent
matrices gives `RegularParameters.inFrame` over the coefficient algebra.
Over the original field, nondegeneracy of the trace pairing implies
nonvanishing of the new Gram determinant by `tangentTrace_det_iff` in
this basis. The construction uses the same frame for any representation
realized on the same system of parameters.
