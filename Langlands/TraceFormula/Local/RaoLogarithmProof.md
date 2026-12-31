# Constructing the logarithm by a flag of images

`raoLogarithm` chooses a closed embedding \(\rho\) of \(G\) into a
general linear group and restricts it to \(J\). Put \(N=\rho(j(z))-1\).
The hypothesis gives \(N^m=0\) for some \(m\).

`RaoLog.block_form` uses the descending flag
\(F_t=\operatorname{im}(N^t)\) from the whole space to zero.
In a basis adapted to this flag, \(N\) sends each step into the next.
The matrix entry calculation in `RaoLog.conjugate_entry` transports the
zero entries to the conjugated representation. Thus the point belongs
to the inverse image of a block unipotent subgroup.

`RaoLog.exists_subgroup` orders the basis by decreasing flag depth.
The resulting matrix is upper unitriangular. Taking the scheme-theoretic
intersection with the upper unitriangular group gives a closed subgroup
\(i:U\to J\) through which the point lifts. The other projection is a
closed embedding as well, so `unitriangularUnipotent` and
`unipotentClosedSubgroup` show that \(U\) is unipotent.

For the lifted point \(v\) in \(U(F)\),
`RaoExponentialProof.exists_isLieExponential` supplies \(Y\) in its Lie
algebra. Set \(X=di(Y)\). Naturality of the series under \(i\) gives
the exponential relation at \(z\). For every representation of \(J\)
of dimension \(n\), the tangent matrix of its restriction to \(U\)
at \(Y\) has \(n\)-th power zero. This proves the required nilpotence
for the same \(X\).
