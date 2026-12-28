# Determinants detecting products of eigenvalues

A word of length \(r\) selects a matrix or its inverse in each position.
Write the tensor product in coordinates indexed by functions from
the positions to the original row indices. Its entries are products
of the corresponding affine matrix coordinates. The determinant
after subtracting \(\zeta I\) is therefore the evaluation of `test`.

At the identity, the tensor is the identity. Thus the determinant
is nonzero if \(\zeta\ne 1\). In the other direction, take one
eigenvector in every position. Their coordinatewise tensor is
nonzero by choosing a nonzero coordinate in each vector. Distributing
the product of sums shows that this tensor is an eigenvector for
the product of the chosen eigenvalues. Taking that product as
\(\zeta\) forces the determinant to vanish.
