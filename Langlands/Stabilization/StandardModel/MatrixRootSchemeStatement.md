# Matrix tangent weights and scheme roots

`MatrixRootSchemeStatement` compares two definitions of an adjoint weight
in a closed complex matrix representation of a connected reductive group.
It takes a split torus whose complex points have the specified chart and
whose characters evaluate as the corresponding coordinate monomials. It
allows a nonmaximal torus. In this case the word “roots” denotes the nonzero
weights, with no assertion that they form a reduced root system.

The proposition requires an injective complex linear map $L$ from the Lie
kernel onto precisely the matrices satisfying `Tangent H`. For every weight,
including zero, the scheme weight condition on $Y$ must be equivalent to
$$
c(z)L(Y)=z^\alpha L(Y)c(z)
$$
for every tuple $z$ of nonzero complex numbers. It explicitly identifies
`IsRoot H c α` with membership of the corresponding character in
`GroupScheme.roots i`. The latter uses `weightSpace` on all test algebras.

This internal comparison links the first-order polynomial test in
`SigmaStatement` to the dual-number model in `GroupScheme.Torus.Weights`.
The two conditions on the chart are those supplied by `MatrixSchemeStatement`.
The proposition can be applied to any such realization. It requires no
choice of a base or order of the roots.
