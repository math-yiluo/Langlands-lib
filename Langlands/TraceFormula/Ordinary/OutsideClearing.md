# Clearing the shell denominators of theta Mellin transforms

`Theta.sum_cleared` gives a quotient of entire functions of finite order for
a finite weighted sum of dyadic cone transforms on a right half-plane. The
index type has a distinguished element. The weights and both tail integrals
for each term must be entire of finite order, and the scaling constant must
be common to the family.

The calculation comes from `DyadicCone.ThetaData.M` in
`Langlands.Global.Hecke.ConeMellin`. Write \(r(s)=l\,2^{ns}\), where \(n\)
is the real dimension, and \(d(s)=1-r(s)^{-1}\). The two geometric sums
in \(M\) give the denominator \(Q(s)=d(s-1)d(s)\). Expanding \(QM\)
formally gives `Theta.numerator`,

\[
 (E_1(s)+E_2(s))Q(s)+B J(s-1)d(s)-A J(s)d(s-1).
\]

This defines an entire function of finite order by the hypotheses,
`EntireOfFiniteOrder.shell`, the affine power bound and closure under
translation, addition, subtraction and multiplication. The same power bound
handles \(Q\) since \(r(s)^{-1}=l^{-1}2^{-ns}\).

On a sufficiently far right half-plane, \(1<|r(s-1)|\le |r(s)|\).
Both factors are then nonzero and `Theta.numerator_eq` follows by field
arithmetic. Equality of the scaling constants gives the same half-plane and
denominator for all terms. The proof distributes multiplication by \(Q\)
over the finite sum and uses `EntireOfFiniteOrder.sum`, proved by induction.
No equality at a zero of \(Q\) is required.

The intended application is the ideal class expression for Hecke factors
in the growth estimates for the outside ratios of Arthur, *A stable trace
formula I*, §3, (3.7)–(3.10) and Lemma 3.2. The denominator calculation
is derived from the cone formula.
