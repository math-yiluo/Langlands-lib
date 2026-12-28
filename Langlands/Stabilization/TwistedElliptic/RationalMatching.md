# Matching points in two central enlargements

In the change of base point in Labesse, *Stable twisted trace formula, elliptic
terms*, IV.2.1, p. 513, the two presentations can use different auxiliary
central tori. `RationalMatchingStatement` isolates the properties of a
comparison modulo these tori needed for `RationalFactorGeometryStatement`.
It keeps the aligned covers, the base point factorization `O`, its defect
and Galois conditions `Base`, and `Commutators` from `AlignedFactorization`.
It requires the class of the quotient coordinate of `O` to be trivial.

`TorusResolution.Alignment.Covers.Matching` relates points before multiplying
on the right by the adjusted base point $y_0$. The relation respects products,
inverses, and Galois action with the target action conjugated by
$d_\sigma=y_0 u_\sigma\sigma(y_0)^{-1}$. It matches the projections from
the ambient covers and admits a match in the target torus for every point
of the enlarged source torus. A point matching a stable torus point must
itself lie in the stable torus. Matching torus points induce compatible
quotient coordinates and compatible actions on the indicated covers.
For a match of a point presenting an ordinary coset, multiplication by
$y_0$ gives the transporter comparison `Corresponds` for the original $w$.

`RationalProductReductionStatement` is the implication from these conditions
to `RationalFactorGeometryStatement`. Its motivation is that for matching
$x,Y$, the ratio of the discrepancy of $Yy_0$ to $d_\sigma$ on the right
matches $x\sigma(x)^{-1}$. Removing the projection of the aligned stable
cover factor then leaves a match of the stable toral factor. The statement
does not require a homomorphic choice of matches.
