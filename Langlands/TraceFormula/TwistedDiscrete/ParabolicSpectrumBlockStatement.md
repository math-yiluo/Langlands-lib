# Parabolic blocks of twisted convolution

`ParabolicSpectrumBlockStatement` states an internal consequence of right
equivariance and the spectral decomposition on the canonical quotient.
Write \(P_Y\) for the orthogonal projection onto the closed submodule
`parabolicSpectrum` of a standard inducing parabolic \(Y\). Standardness
means containment of the specified minimal parabolic whose adelic points
together with the chosen maximal compact give the Iwasawa decomposition.

The first two assertions are
\[
 P_Y\rho(g)=\rho(g)P_Y,\qquad P_Y R(f)=R(f)P_Y
\]
for every adelic point and every test integrable for `Measure.haar`.
Here \(\rho\) is `canonicalL2RightAction` and \(R\) is `canonicalIntegratedAction`.
The intended argument uses right equivariance of the relative wave-packet
transform with range the indicated spectrum. Unitarity gives invariance of
its orthogonal complement, and integration on vectors gives the second identity.
The statement includes the invariance assertions without assuming the
existence of an equivariant transform as an input.

Suppose \(\tau^{-1}\) transports the parabolic, Levi, radical and compact
of \(Y\) to those of \(X\). The source \(X\) may use different induction
data. Let \(U\) multiply by a continuous unitary character \(\chi\) trivial
on \(A_GG(F)\) and then pull back by \(\tau^{-1}\). The statement includes
`TwistCovariant` in the convention
\(\rho(\tau g)U=\chi(g)U\rho(g)\). Put \(T=R(f)U\).
Then \(P_Y T=T P_X\). For another standard parabolic \(Z\) with the same
ambient data as \(Y\), the two alternatives are

* \(P_Z T=T P_X\) if \(Y,Z\) are associate,
* \(P_Z T P_X=0\) otherwise.

The association test is existence of `IsWeylConjugation` for the two
presented Levis. In the intended derivation, `ParabolicSpectrumPullbackStatement`
identifies the source and target subspaces by the unitary \(U\), and
`Global.spectralDecomposition` supplies equality or orthogonality for the
standard target subspaces. In particular, setting \(Z=X\) for common
standard data gives zero diagonal compression when the twist moves the
association class. These are bounded-operator identities before truncation.
They give no trace-class assertion or conclusion about truncated traces.
