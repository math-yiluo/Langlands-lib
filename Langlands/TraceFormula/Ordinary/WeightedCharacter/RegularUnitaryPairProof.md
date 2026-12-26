# Extending a generic unitary equivalence and its inverse

`regularUnitaryPair` proves `RegularUnitaryPairStatement`. It uses the
operator cancellation results of `RationalUnitaryOperatorCancellation`
for the factorizations in `RationalUnitaryPoleFactorization`. The
motivation from Arthur's normalization conditions is described in
`RegularUnitaryPair`.

First consider one direction. Write \(b=rd\), with \(r\) the product
of the listed pole factors and \(d\) nonzero on all unitary characters.
The generic equality \(N(z)=b(z)A(z)\) gives
\[
   \|N(z)v\| = \|v\|\, |b(z)| \quad (z\in D).
\]
`hasClearedUnitaryBound_of_dense` extends the upper bound to every
unitary character. The polynomial operator divisibility theorem
`exists_polynomial_operator_quotient_of_unitary_pole_list` then
gives a single polynomial operator \(Q\) such that \(N=rQ\).
On \(D\) the factor \(r\) is nonzero, so \(T=d^{-1}Q\) agrees with
\(A\) there. Since \(d\) is nowhere zero on the unitary subgroup \(X_u\),
the pair \((d,Q)\), with \(Q(z)=d(z)T(z)\), is a polynomial operator
fraction for \(T\) along all of \(X_u\). Since every column of \(Q\)
is continuous, the columns of \(T\) are continuous there. Density
extends the norm equality for \(T\) and gives linear isometries
everywhere.

Apply this argument to both \(A\) and \(A^{-1}\), obtaining isometries
\(B\) and \(C\). For fixed \(w\) and \(x\) the distance between
\(B(y)C(y)w\) and \(B(y)C(x)w\) equals the distance between
\(C(y)w\) and \(C(x)w\), which tends to zero as \(y\to x\).
Strong continuity of \(B\) now gives continuity of the composite
column. Thus \(BC=1\) extends from \(D\) to the whole unitary subgroup.
The isometry \(B\) is therefore surjective and has inverse \(C\).
Any other strongly continuous extension agrees with \(B\) on each
vector by density, proving uniqueness.
