# Roots of a closed matrix realization

`matrixRootScheme` proves `MatrixRootSchemeStatement`. Assume a connected
reductive group over $\mathbb C$ with a closed matrix representation whose
image on complex points is $H$. A split torus in the group is equipped with
identifications of points and characters compatible with a matrix chart.

Take $L$ to be the representation's differential on the Lie kernel.
The closed immersion gives the monomorphism needed for `MatrixDual.injective`.
By `MatrixDual.range`, the image of $L$ consists precisely of the matrices
satisfying the polynomial tangent condition for $H$. Smoothness gives the
local finite type hypothesis of `MatrixDual.weights`, which identifies the
weight equation for every vector in the kernel.

The character lattice equivalence preserves and reflects nonzero elements.
For such a character the scheme root condition says that its weight space
contains a nonzero vector. Its image under $L$ is a nonzero tangent matrix
satisfying the chart equation. In the reverse direction lift the matrix by
the range equality and use the weight comparison to obtain a nonzero vector
in the scheme weight space. This proves the root equivalence and gives the
same linear map for the simultaneous comparison of all weights.
