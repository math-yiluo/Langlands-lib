# Regular diagonal elements in SL₂

This is a calculation for the split Levi in `SLTwo.volumeGeometricSide` from
the module `SLTwoVolumeWeight`. It identifies a domain on which the
quotient used in the two orbital integrals is the quotient by the full centralizer.

For a normed field $F$, let $D$ be the diagonal subgroup of $G=\mathrm{SL}_2(F)$.
`regularDiagonal F` is the set of $\gamma\in D$ where the polynomial
`SLTwo.discriminant` is nonzero. Substitution of $\gamma=\operatorname{diag}(a,a^{-1})$
gives
\[
  4-\operatorname{tr}(\gamma)^2=4-(a+a^{-1})^2=-(a-a^{-1})^2.
\]
Thus the exceptional set consists of the images of $1$ and $-1$, which can coincide
in characteristic two. `centralizer_regularDiagonal` proves that on the regular set
$G_\gamma=D$. Indeed, commutation forces each off-diagonal entry to vanish by
cancellation using $a\ne a^{-1}$. The reverse inclusion follows from commutativity of
$F^\times$ via `diagonalEquiv`.

For a nontrivially normed locally compact field, `diagonal_punctured` proves that
the identity of $D$ is nonisolated. An open singleton would have open image in $F$
under the inverse of `diagonalEquiv` followed by the open embedding of the units.
A Borel Haar measure $dt$ on $D$ therefore gives zero mass to each exceptional point.
`restrict_regularDiagonal` shows that restriction to the regular set preserves the
measure. In the ultrametric case `volumeGeometricSide_regular` applies this to the
split term with coefficient $-1/2$. This equality of integrals uses no integrability
assumption and supplies no convergence estimate.
